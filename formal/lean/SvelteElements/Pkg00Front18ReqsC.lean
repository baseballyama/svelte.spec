/-
  Annex D.12 (SvelteElements), work package 00-front-18: the requirements that specify the behavior of the
  exports of `svelte/store`, `svelte/reactivity` and `svelte/reactivity/window`
  (conformance.runtime.exports). Each definition is a requirement of a clause: its id, the
  conjunction of the theorems that prove it on the model of the function, and the proof. The statement is that
  of the theorems, so it changes and must be proved again when a model changes. `behaviour` in
  Pkg00Front18.lean gives them to the bindings of the runtimes.
  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-pkg-00-front-18).
-/
import SvelteElements.Pkg00Front18Req
import SvelteStdlib.Date
import SvelteStdlib.ELIntURL
import SvelteStdlib.ExtServer
import SvelteStdlib.ExtToStore
import SvelteStdlib.ExtURL
import SvelteStdlib.FullMapProofs
import SvelteStdlib.FullStoreProofs
import SvelteStdlib.FullURLProofs
import SvelteStdlib.FullWindowProofs
import SvelteStdlib.MapReq
import SvelteStdlib.MapTrack
import SvelteStdlib.Pkg20StdlibReactivity01Calls
import SvelteStdlib.Pkg20StdlibReactivity01Contents
import SvelteStdlib.Pkg20StdlibReactivity01Program
import SvelteStdlib.Pkg20StdlibReactivity01Proofs
import SvelteStdlib.Pkg20StdlibReactivity02Proofs
import SvelteStdlib.Pkg20StdlibReactivity02Table
import SvelteStdlib.Pkg20StdlibReactivity02URL
import SvelteStdlib.Pkg20StdlibReactivity03Proofs
import SvelteStdlib.Pkg20StdlibReactivity03SetOps
import SvelteStdlib.Pkg20StdlibReactivity04Examples
import SvelteStdlib.Pkg20StdlibReactivity04Proofs
import SvelteStdlib.Pkg20StdlibReactivity05
import SvelteStdlib.Pkg20StdlibReactivity05Observed
import SvelteStdlib.Pkg20StdlibReactivity05Proofs
import SvelteStdlib.Pkg20StdlibReactivity06Once
import SvelteStdlib.Pkg20StdlibReactivity06Proofs
import SvelteStdlib.Pkg20StdlibReactivity07Held
import SvelteStdlib.Pkg20StdlibReactivity07Proofs
import SvelteStdlib.Pkg20StdlibReactivity07Query
import SvelteStdlib.Pkg20StdlibReactivity08Objects
import SvelteStdlib.Pkg20StdlibReactivity08Proofs
import SvelteStdlib.Pkg20StdlibReactivity08Sub
import SvelteStdlib.Pkg20StdlibReactivity08To
import SvelteStdlib.Pkg20StdlibReactivity09Notify
import SvelteStdlib.Pkg20StdlibReactivity09Proofs
import SvelteStdlib.Pkg20StdlibReactivity09Trace
import SvelteStdlib.Pkg20StdlibReactivity10Glitch
import SvelteStdlib.Pkg20StdlibReactivity10Proofs
import SvelteStdlib.Pkg20StdlibReactivity10Reqs
import SvelteStdlib.R1920BReactMachine
import SvelteStdlib.R20URL
import SvelteStdlib.SetReq
import SvelteStdlib.StoreProofs
import SvelteStdlib.Subscriber

namespace SvelteElements.Pkg00Front18.Reqs

/-- **lib.store.exports** (sec-svelte-store): The module `svelte/store` MUST export the functions `writable`,
    `readable`, `derived`, `readonly`, `get`, `toStore` and `fromStore`, in both variants
    (sec-stdlib-reactivity-variants). -/
def lib_store_exports : Req := .of "lib.store.exports"
    @SvelteStdlib.Pkg20StdlibReactivity01.store_exports

/-- **lib.store.queue.reentrant** (sec-store-notification-queue): When `set` is called while notifications are
    being delivered, the notifications it enqueues MUST be delivered after all notifications that were already
    queued, in the order they were enqueued, before the outermost `set` returns. -/
def lib_store_queue_reentrant : Req := .of "lib.store.queue.reentrant"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.nested_set
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.outermost_set
    @SvelteStdlib.Pkg20StdlibReactivity09.call_queue))

/-- **lib.store.queue.snapshot** (sec-store-notification-queue): Changes of the subscribers made while the
    notifications are delivered (by run callbacks) MUST NOT change the subscribers notified by a `set`: a
    subscriber that unsubscribes during the delivery still receives the notification that ... -/
def lib_store_queue_snapshot : Req := .of "lib.store.queue.snapshot"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.outermost_set
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.set_notifies
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.late_not_notified
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.first_value
    @SvelteStdlib.Pkg20StdlibReactivity09.subscribe_spec))))

/-- **lib.store.safe-not-equal** (sec-safenotequal): Writing a value to a store whose current value is a primitive
    MUST notify subscribers only if the new value is not `===` to it, except that writing `NaN` when the value
    is `NaN` MUST NOT notify; writing any value when the current ... -/
def lib_store_safe_not_equal : Req := .of "lib.store.safe-not-equal"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.safeEq_spec
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.strictEq_spec
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.same_value
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.set_same
    @SvelteStdlib.Pkg20StdlibReactivity09.set_notifies))))

/-- **lib.store.writable.shape** (sec-storeset): `writable(value, start)` MUST return an object with the own
    enumerable data properties `set`, `update` and `subscribe`, which are functions. -/
def lib_store_writable_shape : Req := .of "lib.store.writable.shape"
    @SvelteStdlib.Pkg20StdlibReactivity09.writable_shape

/-- **lib.store.writable.initial** (sec-storeset): `subscribe(run)` MUST call run synchronously with the current
    value before it returns, and MUST return a function (the unsubscriber). It makes this call once; the new
    subscriber is already subscribed when it is made, so a `set` ... -/
def lib_store_writable_initial : Req := .of "lib.store.writable.initial"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.subscribe_spec
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.first_value
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.first_call_started
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.set_notifies
    @SvelteStdlib.Pkg20StdlibReactivity09.outermost_set))))

/-- **lib.store.writable.set** (sec-storeset): If SafeNotEqual(old value, v) is false, `set(v)` MUST have no
    effect (so `-0` does not replace `0`). Otherwise it MUST store v and, if the store is started
    (sec-storesubscribe), MUST call every subscriber's run callback with v ... -/
def lib_store_writable_set : Req := .of "lib.store.writable.set"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.set_notifies
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.quiet_notifies
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.set_plain
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.set_same
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.nested_set
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.outermost_set
    @SvelteStdlib.Pkg20StdlibReactivity09.started_iff))))))

/-- **lib.store.writable.order** (sec-storeset): Subscribers MUST be notified in the order in which they
    subscribed; a function subscribed several times MUST be called once per subscription. -/
def lib_store_writable_order : Req := .of "lib.store.writable.order"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.notified_sorted
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.delivery_origin
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.quiet_notifies
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.set_plain
    @SvelteStdlib.Pkg20StdlibReactivity09.outermost_set))))

/-- **lib.store.writable.invalidate** (sec-storeset): `subscribe` MUST accept an optional second argument, an
    invalidate callback; `set` MUST call the invalidate callback of each subscriber that it notifies, with no
    arguments, before it makes the first run call of its delivery (step ... -/
def lib_store_writable_invalidate : Req := .of "lib.store.writable.invalidate"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.set_notifies
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.delivery_origin
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.notified_value
    @SvelteStdlib.Pkg20StdlibReactivity09.subscribe_spec)))

/-- **lib.store.writable.idle-set** (sec-storeset): `set` and `update` on a store without subscribers MUST store
    the new value, if SafeNotEqual(old value, new value) is true, without calling start; the next subscriber
    receives the value that the store then has, unless start sets ... -/
def lib_store_writable_idle_set : Req := .of "lib.store.writable.idle-set"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.idle_set
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.update_spec
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.call_set
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.subscribe_spec
    @SvelteStdlib.Pkg20StdlibReactivity09.first_value))))

/-- **lib.store.writable.update** (sec-storeset): `update(fn)` MUST call fn with the current value as its only
    argument and then behave as `set` with the result. -/
def lib_store_writable_update : Req := .of "lib.store.writable.update"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.update_spec
    @SvelteStdlib.Pkg20StdlibReactivity09.call_set)

/-- **lib.store.writable.start** (sec-storeset): start MUST be called with the arguments `set` and `update`
    exactly when the number of subscribers goes from zero to one, before the run callback of that subscriber
    is called. -/
def lib_store_writable_start : Req := .of "lib.store.writable.start"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.start_calls
    @SvelteStdlib.Pkg20StdlibReactivity09.subscribe_spec)

/-- **lib.store.writable.start-set** (sec-storeset): Unless the store is stopping (sec-storesubscribe), values
    passed to `set` synchronously by start MUST NOT be delivered as notifications; the first call of the first
    subscriber's run callback MUST have the last value set, and ... -/
def lib_store_writable_start_set : Req := .of "lib.store.writable.start-set"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.start_set_silent
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.subscribe_spec
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.first_value
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.started_iff
    @SvelteStdlib.Pkg20StdlibReactivity09.joined_during_set))))

/-- **lib.store.writable.stop** (sec-storeset): When the number of subscribers of a started store that is not
    stopping (sec-storesubscribe) goes from one to zero, the function returned by start (if any) MUST be
    called, once unless it calls an unsubscriber of the store itself; ... -/
def lib_store_writable_stop : Req := .of "lib.store.writable.stop"
    (And.intro @SvelteStdlib.Store.unsubscribe_writable_stop
    (And.intro @SvelteStdlib.Store.subscribe_writable_start
    @SvelteStdlib.Store.reach_started_iff_subscribers))

/-- **lib.store.writable.stop-result** (sec-storeset): A falsy return value of start MUST be ignored. A truthy
    return value that is not callable MUST make the call of the last unsubscriber throw a `TypeError`. -/
def lib_store_writable_stop_result : Req := .of "lib.store.writable.stop-result"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.subscribe_spec
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.stop_started
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.stopOr_spec
    @SvelteStdlib.Pkg20StdlibReactivity09.last_unsubscribe)))

/-- **lib.store.writable.invalidate-unsubscribe** (sec-storeset): When an invalidate callback called by `set`
    unsubscribes a subscriber that `set` has not yet invalidated, that subscriber MUST NOT be notified of the
    value. -/
def lib_store_writable_invalidate_unsubscribe : Req := .of "lib.store.writable.invalidate-unsubscribe"
    @SvelteStdlib.Pkg20StdlibReactivity09.left_not_notified

/-- **lib.store.writable.invalidate-subscribe** (sec-storeset): When an invalidate callback called by `set`
    subscribes a new subscriber, that subscriber's run callback MUST be called with the new value by its own
    `subscribe`, and MUST be called with it a second time when the notifications of ... -/
def lib_store_writable_invalidate_subscribe : Req := .of "lib.store.writable.invalidate-subscribe"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.joined_during_set
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.subscribe_spec
    @SvelteStdlib.Pkg20StdlibReactivity09.set_notifies))

/-- **lib.store.writable.invalidate-set** (sec-storeset): When an invalidate callback called by `set` sets the
    store to another value, the nested `set` MUST be performed completely as sec-storeset states, and the
    outer `set` MUST then deliver the later value, not the value it was called ... -/
def lib_store_writable_invalidate_set : Req := .of "lib.store.writable.invalidate-set"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.call_set
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.set_notifies
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.notified_value
    @SvelteStdlib.Pkg20StdlibReactivity09.delivery_origin)))

/-- **lib.store.writable.unsubscribe-idempotent** (sec-storeset): Calling an unsubscriber more than once MUST have
    no effect after the first call; in particular it MUST NOT call the stop function again, unless the store
    is stopping (sec-storesubscribe). -/
def lib_store_writable_unsubscribe_idempotent : Req := .of "lib.store.writable.unsubscribe-idempotent"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.unsubscribe_idempotent
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.unsubscribe_again
    @SvelteStdlib.Pkg20StdlibReactivity09.stopping_iff))

/-- **lib.store.readable** (sec-store-readable): `readable(value, start)` MUST return an object whose only own
    property is `subscribe`, which behaves as the `subscribe` of `writable(value, start)`; start receives
    `set` and `update` functions of that writable store. -/
def lib_store_readable : Req := .of "lib.store.readable"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.readable_shape
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.call_set
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity09.update_spec
    @SvelteStdlib.Pkg20StdlibReactivity09.subscribe_spec)))

/-- **lib.store.subscribe-to-store** (sec-subscribetostore): `get` and `derived` MUST accept a store whose
    `subscribe` returns an object with an `unsubscribe` method, and MUST call that method, with the object as
    `this`, to unsubscribe. -/
def lib_store_subscribe_to_store : Req := .of "lib.store.subscribe-to-store"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity08.Sub.get_object
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity08.Sub.target_method
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity08.Sub.closeAll_spec
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity08.Sub.derived_start
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity08.Sub.derived_current
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity08.Sub.derived_stop
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity08.Sub.derived_accepts
    @SvelteStdlib.Pkg20StdlibReactivity08.Sub.derived_ends)))))))

/-- **lib.store.untracked-subscribe** (sec-subscribetostore): Reads and writes of signals made by `subscribe`, or
    by a start function it calls, when it is called by `get` or `derived` MUST NOT add dependencies to the
    active reaction and MUST NOT throw `state_unsafe_mutation`. -/
def lib_store_untracked_subscribe : Req := .of "lib.store.untracked-subscribe"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity08.Sub.subTo_deps
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity08.Sub.subscribe_writes
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity08.Sub.get_deps
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity08.Sub.openAll_spec
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity08.Sub.derived_start
    @SvelteStdlib.Pkg20StdlibReactivity08.From.get_spec)))))

/-- **lib.store.derived.single** (sec-derivedstart): When stores is not an array, fn MUST be called with the value
    of that store as its first argument. -/
def lib_store_derived_single : Req := .of "lib.store.derived.single"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity10.single
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity10.fn_values
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity10.before_fn
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity10.sync_run
    @SvelteStdlib.Pkg20StdlibReactivity10.derive_kind))))

/-- **lib.store.derived.array** (sec-derivedstart): When stores is an array, fn MUST be called with an array of
    the values of its elements, in order, as its first argument. An empty array MUST be accepted. -/
def lib_store_derived_array : Req := .of "lib.store.derived.array"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity10.array
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity10.fn_values
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity10.array_empty
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity10.sync_run
    @SvelteStdlib.Pkg20StdlibReactivity10.derive_kind))))

/-- **lib.store.derived.auto** (sec-derivedstart): When the `length` of fn is less than 2 (including a callback
    whose second parameter has a default value or is a rest parameter), the value returned by fn MUST become
    the value of the store (written with `set`, so subject to ... -/
def lib_store_derived_auto : Req := .of "lib.store.derived.auto"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity10.auto
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity10.set_run
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity10.derive_kind
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity10.length_eq
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity10.single
    @SvelteStdlib.Pkg20StdlibReactivity10.array)))))

/-- **lib.store.derived.manual** (sec-derivedstart): When the `length` of fn is 2 or more, fn MUST receive `set`
    and `update` functions of the derived store, its return value MUST NOT become the value, and the value
    MUST be initialValue (undefined if absent) until set or update is ... -/
def lib_store_derived_manual : Req := .of "lib.store.derived.manual"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity10.manual
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity10.manual_wrote
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity10.sync_run
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity10.derive_kind
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity10.single
    @SvelteStdlib.Pkg20StdlibReactivity10.array)))))

/-- **lib.store.derived.cleanup** (sec-derivedstart): When fn has two or more parameters and returns a function,
    that function MUST be called before the next call of fn and when the store stops; a return value that is
    not a function MUST be ignored. -/
def lib_store_derived_cleanup : Req := .of "lib.store.derived.cleanup"
    (And.intro @SvelteStdlib.FullStore.cleanup_count
    (And.intro @SvelteStdlib.FullStore.sync_log
    @SvelteStdlib.FullStore.cinv_step))

/-- **lib.store.derived.lazy** (sec-derivedstart): A derived store MUST NOT subscribe to its dependencies before
    it has a subscriber, and MUST unsubscribe from all of them when its last subscriber unsubscribes; fn MUST
    be called for the first time after all dependencies have been ... -/
def lib_store_derived_lazy : Req := .of "lib.store.derived.lazy"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity10.lazy_subscribe
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity10.lazy_call
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity10.lazy_unsubscribe
    @SvelteStdlib.Pkg20StdlibReactivity10.lazy_idle)))

/-- **lib.store.derived.stopped** (sec-derivedstart): After a derived store has stopped, a notification from a
    dependency that was already queued and is delivered later MUST NOT call fn. (When the cleanup function
    that step 5.b of sec-derivedstart calls stops the store, the ... -/
def lib_store_derived_stopped : Req := .of "lib.store.derived.stopped"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity10.stopped
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity10.stopped_call
    @SvelteStdlib.Pkg20StdlibReactivity10.lazy_unsubscribe))

/-- **lib.store.derived.glitch-free** (sec-derivedstart): fn MUST NOT be called while the index of a dependency is
    pending (the dependency has been invalidated and has not delivered a value since), however many
    dependencies there are, except when the cleanup function that the same ... -/
def lib_store_derived_glitch_free : Req := .of "lib.store.derived.glitch-free"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity10.glitch_free
    @SvelteStdlib.Pkg20StdlibReactivity10.once)

/-- **lib.store.derived.reentrant-write** (sec-derivedstart): pending is a set, so the first value that a
    dependency delivers clears its index, however many times it was invalidated before: when a subscriber of a
    dependency writes the dependency again while the notifications of an earlier ... -/
def lib_store_derived_reentrant_write : Req := .of "lib.store.derived.reentrant-write"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity10.reentrant_write
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity10.in_order
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity10.run_waits
    @SvelteStdlib.Pkg20StdlibReactivity10.reentrant_queue)))

/-- **lib.store.derived.unequal-paths** (sec-derivedstart): When the notification of a dependency is delivered
    before another dependency, which depends on the same written store through a longer path, has been
    recomputed, fn MUST be called with the old value of the latter, and again when ... -/
def lib_store_derived_unequal_paths : Req := .of "lib.store.derived.unequal-paths"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity10.reentrant_write
    @SvelteStdlib.Pkg20StdlibReactivity10.twice)

/-- **lib.store.derived.restart** (sec-derivedstart): When a derived store is started again after it stopped, its
    first subscriber MUST receive the last value the store had, unless fn sets another value synchronously. -/
def lib_store_derived_restart : Req := .of "lib.store.derived.restart"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity10.restart
    @SvelteStdlib.Pkg20StdlibReactivity10.valueAt_append)

/-- **lib.store.derived.falsy** (sec-derivedstart): `derived` MUST throw an `Error` when stores is falsy, or is an
    array that has an element that is falsy and not undefined (for example `null` or `0`). -/
def lib_store_derived_falsy : Req := .of "lib.store.derived.falsy"
    @SvelteStdlib.Pkg20StdlibReactivity10.falsy

/-- **lib.store.readonly** (sec-store-readonly): `readonly(store)` MUST return an object whose only own property
    is `subscribe`, a function that calls `store.subscribe` with store as the `this` value and the same
    arguments, and returns its result. -/
def lib_store_readonly : Req := .of "lib.store.readonly"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity08.Objects.readonly_keys
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity08.Objects.readonly_subscribe
    @SvelteStdlib.Pkg20StdlibReactivity08.Objects.readonly_returns))

/-- **lib.store.get** (sec-store-get): `get(store)` MUST subscribe to store, unsubscribe immediately, and return
    the last value passed synchronously to the run callback (undefined if none); when store is undefined or
    null it MUST return undefined. -/
def lib_store_get : Req := .of "lib.store.get"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity08.Sub.get_object
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity08.Sub.get_nullish
    @SvelteStdlib.Pkg20StdlibReactivity08.From.get_spec))

/-- **lib.store.tostore.readable** (sec-store-tostore): `toStore(get)` without a truthy set argument MUST return
    an object whose only own property is `subscribe`. -/
def lib_store_tostore_readable : Req := .of "lib.store.tostore.readable"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity08.Objects.tostore_readable
    @SvelteStdlib.Pkg20StdlibReactivity08.Objects.tostore_returns)

/-- **lib.store.tostore.initial** (sec-store-tostore): In the client variant, the first subscriber MUST receive
    the value of get at the time it subscribes, even if that value changed after `toStore` was called. This
    holds each time the store is started, including after its last ... -/
def lib_store_tostore_initial : Req := .of "lib.store.tostore.initial"
    @SvelteStdlib.FullStore.tostore_initial

/-- **lib.store.tostore.outlives-parent** (sec-store-tostore): In the client variant, destroying the effect that
    was active when `toStore` was called MUST NOT stop a store that still has subscribers: later changes of
    the signals read by get MUST still be delivered when effects are flushed. -/
def lib_store_tostore_outlives_parent : Req := .of "lib.store.tostore.outlives-parent"
    @SvelteStdlib.FullStore.Ext.tostore_outlives_parent

/-- **lib.store.tostore.update** (sec-store-tostore): In the client variant, while the store has subscribers and
    was started while the effect that was active when `toStore` was called was not destroyed (or with no such
    effect), a change of the signals read by get MUST make get run ... -/
def lib_store_tostore_update : Req := .of "lib.store.tostore.update"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity08.To.update
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity08.To.outdated_iff
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity08.To.value_delivered
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity08.To.write_log
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity08.To.stopped
    @SvelteStdlib.Pkg20StdlibReactivity08.To.refresh_spec)))))

/-- **lib.store.tostore.writable** (sec-store-tostore): `toStore(get, set)` MUST return an object with own
    properties `set`, `update` and `subscribe`; `set` MUST be the set argument, and `update(fn)` MUST call set
    with the result of calling fn with the result of get. -/
def lib_store_tostore_writable : Req := .of "lib.store.tostore.writable"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity08.Objects.tostore_writable
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity08.Objects.update_user
    @SvelteStdlib.Pkg20StdlibReactivity08.Objects.tostore_returns))

/-- **lib.store.fromstore.untracked** (sec-fromstoreobject): Reading `current` while IsTrackingContext() is false
    MUST return `get(store)`, subscribing to the store and unsubscribing again. -/
def lib_store_fromstore_untracked : Req := .of "lib.store.fromstore.untracked"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity08.From.current_is_get
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity08.From.untracked_read
    @SvelteStdlib.Pkg20StdlibReactivity08.From.get_spec))

/-- **lib.store.fromstore.reactive** (sec-fromstoreobject): A reaction that read `current` MUST re-run when the
    store delivers a new value; the store MUST stay subscribed while an effect depends on `current`, directly
    or through deriveds, and MUST be unsubscribed when no reaction depends ... -/
def lib_store_fromstore_reactive : Req := .of "lib.store.fromstore.reactive"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity08.From.delivery_reruns_effect
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity08.From.delivery_reruns_derived
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity08.From.delivery_reread_derived
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity08.From.current_tracked
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity08.From.delivered_value
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity08.From.at_most_one
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity08.From.subscribed_while_read
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity08.From.unsubscribed_after
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity08.From.unsubscribed_after_derived
    @SvelteStdlib.Pkg20StdlibReactivity08.From.subscribed_or_outdated)))))))))

/-- **lib.store.fromstore.setter** (sec-fromstoreobject): If store has a property `set`, assigning to `current`
    MUST call `store.set` with the assigned value; otherwise `current` MUST be an accessor property without a
    setter. -/
def lib_store_fromstore_setter : Req := .of "lib.store.fromstore.setter"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity08.Objects.fromstore_property
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity08.Objects.fromstore_assign
    @SvelteStdlib.Pkg20StdlibReactivity08.Objects.fromstore_returns))

/-- **lib.reactivity.exports** (sec-svelte-reactivity): The module `svelte/reactivity` MUST export the bindings
    `SvelteMap`, `SvelteSet`, `SvelteDate`, `SvelteURL`, `SvelteURLSearchParams`, `MediaQuery` and
    `createSubscriber`, in both variants. -/
def lib_reactivity_exports : Req := .of "lib.reactivity.exports"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity01.reactivity_exports
    @SvelteStdlib.Pkg20StdlibReactivity01.reactivity_classes)

/-- **lib.reactivity.builtins.subclass** (sec-reactive-builtins): In the client variant, an instance of
    `SvelteMap`, `SvelteSet`, `SvelteDate`, `SvelteURL` or `SvelteURLSearchParams` MUST be `instanceof` the
    corresponding built-in constructor, and the built-in methods called on it with ... -/
def lib_reactivity_builtins_subclass : Req := .of "lib.reactivity.builtins.subclass"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity01.subclass_instanceof
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity01.subclass_instanceof_searchParams
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity01.subclass_program
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity01.native_same_as_builtin
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity01.url_contents
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity01.params_contents
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity01.new_contents
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity01.new_url_contents
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity01.reads_keep
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity01.getOrInsert_contents
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity01.own_through_chain
    @SvelteStdlib.Pkg20StdlibReactivity01.native_query)))))))))))

/-- **lib.reactivity.builtins.untracked** (sec-reactive-builtins): A read made while IsTrackingContext() is false
    (outside any reaction, or inside `untrack`) MUST return the same result as in a reaction but MUST NOT
    record a dependency. -/
def lib_reactivity_builtins_untracked : Req := .of "lib.reactivity.builtins.untracked"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity04.untracked_same
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity04.untracked_no_dependency
    @SvelteStdlib.Pkg20StdlibReactivity04.untracked))

/-- **lib.reactivity.builtins.brand** (sec-reactive-builtins-brand): Calling an overriding method of a class of
    this clause that refers to an internal slot of its class (for example `SvelteMap.prototype.get` or
    `SvelteSet.prototype.add`) with a `this` value that is a plain instance of the built-in ... -/
def lib_reactivity_builtins_brand : Req := .of "lib.reactivity.builtins.brand"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity01.brand
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity01.brand_call
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity01.brand_setter
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity01.brand_computed
    @SvelteStdlib.Pkg20StdlibReactivity01.overrides_own))))

/-- **lib.reactivity.owned.derived** (sec-createinstancesource): A `SvelteMap`, `SvelteSet`, `SvelteDate`,
    `SvelteURL` or `SvelteURLSearchParams` created while a derived is evaluated MUST be writable during that
    evaluation without throwing `state_unsafe_mutation`. -/
def lib_reactivity_owned_derived : Req := .of "lib.reactivity.owned.derived"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity04.owned_derived
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity04.owned_derived_computed
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity04.new_owned
    @SvelteStdlib.Pkg20StdlibReactivity04.searchParams_owned)))

/-- **lib.reactivity.owned.effect** (sec-createinstancesource): Outside experimental async mode, an effect that
    creates a `SvelteMap`, `SvelteSet`, `SvelteDate`, `SvelteURL` or `SvelteURLSearchParams` (including the
    `searchParams` object of a `SvelteURL` it creates), reads it (itself, or ... -/
def lib_reactivity_owned_effect : Req := .of "lib.reactivity.owned.effect"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity04.owned_effect
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity04.owned_effect_not_scheduled
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity04.owned_effect_any_path
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity04.new_owned
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity04.searchParams_owned
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity04.written_nested
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity04.written_through
    @SvelteStdlib.Pkg20StdlibReactivity04.owned_effect_async)))))))

/-- **lib.reactivity.unsafe-mutation** (sec-createinstancesource): Calling a mutating method of an instance of a
    class of `svelte/reactivity` that was created outside the reaction MUST throw a runtime error with code
    `state_unsafe_mutation` when it is called, outside `untrack`, while a derived ... -/
def lib_reactivity_unsafe_mutation : Req := .of "lib.reactivity.unsafe-mutation"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity04.unsafe_mutation
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity04.mutation_allowed
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity04.legacy_block
    @SvelteStdlib.Pkg20StdlibReactivity04.computed_blocked)))

/-- **lib.reactivity.builtins.shallow** (sec-reactive-builtins): Values stored in a `SvelteMap` or `SvelteSet`
    MUST be stored as given and MUST NOT be made reactive: mutating a property of a stored object that is not
    itself reactive (such as a state proxy, sec-state-proxies) MUST NOT ... -/
def lib_reactivity_builtins_shallow : Req := .of "lib.reactivity.builtins.shallow"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity03.shallow
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity03.shallow_through_get
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity03.ordinary_later
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity03.stores_argument
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity03.stored_as_given
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity03.shallow_any
    @SvelteStdlib.Pkg20StdlibReactivity03.read_deps))))))

/-- **lib.reactivity.builtins.iterators** (sec-reactive-builtins): `keys()`, `values()`, `entries()` and
    `[Symbol.iterator]()` of a `SvelteMap` or a `SvelteSet` MUST return an iterator created by the
    corresponding method of `Map.prototype` or `Set.prototype` (an object whose prototype is ... -/
def lib_reactivity_builtins_iterators : Req := .of "lib.reactivity.builtins.iterators"
    @SvelteStdlib.Pkg20StdlibReactivity01.iterators

/-- **lib.reactivity.map.constructor** (sec-sveltemap-constructor): `new SvelteMap(iterable)` MUST create a map
    with the entries of iterable, in order; `new SvelteMap()`, `new SvelteMap(undefined)` and `new
    SvelteMap(null)` MUST create an empty map. -/
def lib_reactivity_map_constructor : Req := .of "lib.reactivity.map.constructor"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity02.map_constructor
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity02.map_constructor_empty
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity02.map_of_arrays
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity02.contents_keys
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity02.contents_lookup
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity02.firstOcc_order
    @SvelteStdlib.Pkg20StdlibReactivity02.firstOcc_nodup))))))

/-- **lib.reactivity.map.constructor-invalid** (sec-sveltemap-constructor): `new SvelteMap(iterable)` MUST throw a
    `TypeError` when iterable is truthy and not iterable, or when one of its elements is not iterable and not
    an Object. In development mode it MUST throw a `TypeError` whenever `new ... -/
def lib_reactivity_map_constructor_invalid : Req := .of "lib.reactivity.map.constructor-invalid"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity02.map_not_iterable
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity02.map_bad_element
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity02.map_dev_throws
    @SvelteStdlib.Pkg20StdlibReactivity02.nativeMap_throws)))

/-- **lib.reactivity.map.constructor-unvalidated** (sec-sveltemap-constructor): In production mode, the client
    variant MUST create an empty map when iterable is falsy (including `0`, `false`, `NaN` and `0n`), and MUST
    take the first two values of the iteration of an element as its key and value, so that the ... -/
def lib_reactivity_map_constructor_unvalidated : Req := .of "lib.reactivity.map.constructor-unvalidated"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity02.map_prod_falsy
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity02.falsy_iff
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity02.element_first_two
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity02.map_prod_gives
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity02.map_constructor
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity02.string_element
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity02.map_prod_of_strings
    @SvelteStdlib.Pkg20StdlibReactivity02.map_prod_bad_element)))))))

/-- **lib.reactivity.map.get-present** (sec-sveltemap-has): A reaction that called `get(k)` or `has(k)` while `k`
    was a key of the map MUST re-run when the value of `k` is changed by `set` (to a value that is not
    IsStrictlyEqual to the previous one), when `k` is deleted, and when the map ... -/
def lib_reactivity_map_get_present : Req := .of "lib.reactivity.map.get-present"
    (And.intro @SvelteStdlib.SMap.get_present_notified
    @SvelteStdlib.SMap.no_lost_change)

/-- **lib.reactivity.map.get-present-isolated** (sec-sveltemap-has): A reaction that only called `get(k)` or
    `has(k)` while `k` was a key of the map MUST NOT re-run when another key is added, deleted or changed. -/
def lib_reactivity_map_get_present_isolated : Req := .of "lib.reactivity.map.get-present-isolated"
    (And.intro @SvelteStdlib.SMap.get_present_isolated
    (And.intro @SvelteStdlib.SMap.set_frame
    @SvelteStdlib.SMap.delete_frame))

/-- **lib.reactivity.map.get-absent** (sec-sveltemap-has): A reaction that called `get(k)` or `has(k)` while `k`
    was not a key of the map MUST re-run when a key is added to the map. -/
def lib_reactivity_map_get_absent : Req := .of "lib.reactivity.map.get-absent"
    @SvelteStdlib.SMap.get_absent_notified

/-- **lib.reactivity.map.keys** (sec-sveltemap-size): A reaction that called `keys()` MUST re-run when a key is
    added or deleted, and when a non-empty map is cleared. -/
def lib_reactivity_map_keys : Req := .of "lib.reactivity.map.keys"
    (And.intro @SvelteStdlib.SMap.whole_notified
    @SvelteStdlib.SMap.no_lost_change)

/-- **lib.reactivity.map.values** (sec-sveltemap-size): A reaction that called `values()`, `entries()`,
    `forEach(...)` or iterated the map with `for...of` or spread MUST re-run when a key is added or deleted,
    when a non-empty map is cleared, and when the value of any key is changed. -/
def lib_reactivity_map_values : Req := .of "lib.reactivity.map.values"
    (And.intro @SvelteStdlib.SMap.whole_notified
    @SvelteStdlib.SMap.no_lost_change)

/-- **lib.reactivity.map.size** (sec-sveltemap-size): A reaction that read `size` MUST re-run when the number of
    entries changes, and MUST NOT re-run when only the value of an existing key changes. -/
def lib_reactivity_map_size : Req := .of "lib.reactivity.map.size"
    (And.intro @SvelteStdlib.SMap.whole_notified
    @SvelteStdlib.SMap.size_value_change)

/-- **lib.reactivity.map.set-same** (sec-sveltemap-set): `set(k, v)` where `k` is a key whose value is
    IsStrictlyEqual to `v` MUST NOT re-run any reaction that read `get(k)`, `has(k)`, `size`, `values()` or
    `entries()`; the entry still takes the value `v` (so writing `-0` over `+0` ... -/
def lib_reactivity_map_set_same : Req := .of "lib.reactivity.map.set-same"
    (And.intro @SvelteStdlib.SMap.set_same
    @SvelteStdlib.SMap.write_data)

/-- **lib.reactivity.map.set-nan** (sec-sveltemap-set): Because values are compared with IsStrictlyEqual, `set(k,
    NaN)` where the value of `k` is `NaN` MUST re-run the reactions that read `get(k)`. -/
def lib_reactivity_map_set_nan : Req := .of "lib.reactivity.map.set-nan"
    @SvelteStdlib.SMap.get_present_notified

/-- **lib.reactivity.map.set-returns** (sec-sveltemap-set): `set` MUST return the map. -/
def lib_reactivity_map_set_returns : Req := .of "lib.reactivity.map.set-returns"
    @SvelteStdlib.Pkg20StdlibReactivity03.map_set_returns

/-- **lib.reactivity.map.delete-absent** (sec-sveltemap-delete): `delete(k)` where `k` is not a key MUST return
    false and MUST NOT re-run any reaction. -/
def lib_reactivity_map_delete_absent : Req := .of "lib.reactivity.map.delete-absent"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity03.map_delete_absent
    @SvelteStdlib.Pkg20StdlibReactivity03.map_delete_absent_anywhere)

/-- **lib.reactivity.map.write-one-change** (sec-sveltemap-clear): The writes that one call of `set`, `delete` or
    `clear` makes to the sources of the map MUST be one change for eager effects: an `$inspect` callback that
    depends on several of these sources is called once per call, after all of ... -/
def lib_reactivity_map_write_one_change : Req := .of "lib.reactivity.map.write-one-change"
    @SvelteStdlib.SMap.write_one_change

/-- **lib.reactivity.map.clear-empty** (sec-sveltemap-clear): `clear()` on an empty map MUST NOT re-run any
    reaction. -/
def lib_reactivity_map_clear_empty : Req := .of "lib.reactivity.map.clear-empty"
    @SvelteStdlib.SMap.delete_absent_clear_empty

/-- **lib.reactivity.map.getorinsert** (sec-sveltemap-getorinsertcomputed): `getOrInsert(k, v)` MUST insert `v`
    when `k` is not a key, notifying like `set`, and MUST return the value of `k` after that; when `k` is a
    key it MUST NOT change the map. -/
def lib_reactivity_map_getorinsert : Req := .of "lib.reactivity.map.getorinsert"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity03.getOrInsert_like_set
    @SvelteStdlib.Pkg20StdlibReactivity03.isMap_set)

/-- **lib.reactivity.map.getorinsertcomputed** (sec-sveltemap-getorinsertcomputed): `getOrInsertComputed(k, f)`
    MUST call `f(k)` once and insert its result when `k` is not a key, and MUST NOT call `f` when `k` is a
    key. When `k` is not a key and the call is not allowed to write (sec-checkmutation), it MUST throw ... -/
def lib_reactivity_map_getorinsertcomputed : Req := .of "lib.reactivity.map.getorinsertcomputed"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity04.computed_present
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity04.computed_not_allowed
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity04.computed_blocked
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity04.computed_absent
    @SvelteStdlib.Pkg20StdlibReactivity04.computed_exec))))

/-- **lib.reactivity.map.getorinsertcomputed-callable** (sec-sveltemap-getorinsertcomputed):
    `getOrInsertComputed(k, f)` MUST throw a `TypeError`, without changing the map, if `f` is not callable,
    also when `k` is a key. -/
def lib_reactivity_map_getorinsertcomputed_callable : Req := .of "lib.reactivity.map.getorinsertcomputed-callable"
    @SvelteStdlib.SMap.getOrInsertComputed_callable

/-- **lib.reactivity.map.getorinsert-tracks** (sec-sveltemap-getorinsertcomputed): `getOrInsert` and
    `getOrInsertComputed` MUST read the key like `get`: a reaction that called them re-runs when the value of
    the key changes. -/
def lib_reactivity_map_getorinsert_tracks : Req := .of "lib.reactivity.map.getorinsert-tracks"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity03.getOrInsert_tracks
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity03.inserts_reads
    @SvelteStdlib.Pkg20StdlibReactivity03.own_untracked))

/-- **lib.reactivity.set.constructor** (sec-svelteset-constructor): `new SvelteSet(iterable)` MUST create a set
    with the distinct elements of iterable in order of first occurrence; with no argument, `undefined` or
    `null` it MUST create an empty set; a truthy non-iterable argument MUST throw a ... -/
def lib_reactivity_set_constructor : Req := .of "lib.reactivity.set.constructor"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity02.set_constructor
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity02.set_of_array
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity02.set_constructor_empty
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity02.set_not_iterable
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity02.set_dev_throws
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity02.nativeSet_throws
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity02.firstOcc_order
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity02.firstOcc_nodup
    @SvelteStdlib.Pkg20StdlibReactivity02.mem_firstOcc))))))))

/-- **lib.reactivity.set.constructor-unvalidated** (sec-svelteset-constructor): In production mode, the client
    variant MUST create an empty set when iterable is falsy (including `0`, `false`, `NaN` and `0n`). -/
def lib_reactivity_set_constructor_unvalidated : Req := .of "lib.reactivity.set.constructor-unvalidated"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity02.set_prod_falsy
    @SvelteStdlib.Pkg20StdlibReactivity02.falsy_iff)

/-- **lib.reactivity.set.has-present** (sec-svelteset-has): A reaction that called `has(v)` while `v` was an
    element MUST re-run when `v` is deleted and when the set is cleared, and MUST NOT re-run when other
    elements are added or deleted. -/
def lib_reactivity_set_has_present : Req := .of "lib.reactivity.set.has-present"
    @SvelteStdlib.SSet.has_present

/-- **lib.reactivity.set.has-absent** (sec-svelteset-has): A reaction that called `has(v)` while `v` was not an
    element MUST re-run when an element is added. -/
def lib_reactivity_set_has_absent : Req := .of "lib.reactivity.set.has-absent"
    @SvelteStdlib.SSet.has_absent

/-- **lib.reactivity.set.iterate** (sec-svelteset-read-methods): A reaction that called `values()`, `keys()`,
    `entries()`, `forEach(...)` or iterated the set MUST re-run when an element is added or deleted and when a
    non-empty set is cleared. -/
def lib_reactivity_set_iterate : Req := .of "lib.reactivity.set.iterate"
    (And.intro @SvelteStdlib.SSet.whole_notified
    @SvelteStdlib.SSet.Ext.values_iterator)

/-- **lib.reactivity.set.size** (sec-svelteset-read-methods): A reaction that read `size` MUST re-run when the
    number of elements changes. -/
def lib_reactivity_set_size : Req := .of "lib.reactivity.set.size"
    @SvelteStdlib.SSet.whole_notified

/-- **lib.reactivity.set.set-methods** (sec-svelteset-read-methods): A reaction that called `isDisjointFrom`,
    `isSubsetOf` or `isSupersetOf` on a `SvelteSet` MUST re-run when an element of that set is added or
    deleted. -/
def lib_reactivity_set_set_methods : Req := .of "lib.reactivity.set.set-methods"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity03.set_op_reruns
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity03.set_op_result
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity03.runOp_native
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity03.native_facts
    @SvelteStdlib.Pkg20StdlibReactivity03.own_untracked))))

/-- **lib.reactivity.set.set-like-result** (sec-svelteset-read-methods): `difference`, `intersection`,
    `symmetricDifference` and `union` called on a `SvelteSet` MUST return a new `SvelteSet` with the elements
    of the built-in result, and a reaction that called them MUST re-run when an element of the ... -/
def lib_reactivity_set_set_like_result : Req := .of "lib.reactivity.set.set-like-result"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity03.set_like_result
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity03.runOp_native
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity03.native_nodup
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity03.native_facts
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity03.set_op_reruns
    @SvelteStdlib.Pkg20StdlibReactivity03.own_untracked)))))

/-- **lib.reactivity.set.add-present** (sec-svelteset-add): `add(v)` where `v` is already an element MUST NOT
    re-run any reaction, and MUST return the set. -/
def lib_reactivity_set_add_present : Req := .of "lib.reactivity.set.add-present"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity03.set_add_present
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity03.set_add_returns
    @SvelteStdlib.Pkg20StdlibReactivity03.set_add_present_anywhere))

/-- **lib.reactivity.set.delete-absent** (sec-svelteset-clear): `delete(v)` where `v` is not an element MUST
    return false and MUST NOT re-run any reaction; `clear()` of an empty set MUST NOT re-run any reaction. -/
def lib_reactivity_set_delete_absent : Req := .of "lib.reactivity.set.delete-absent"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity03.set_delete_absent
    @SvelteStdlib.Pkg20StdlibReactivity03.set_delete_absent_anywhere)

/-- **lib.reactivity.set.methods-installed** (sec-svelteset-lazy-methods): In the client variant, after a
    `SvelteSet` has been constructed, `SvelteSet.prototype` MUST have own properties `forEach`,
    `isDisjointFrom`, `isSubsetOf`, `isSupersetOf`, `difference`, `intersection`, `symmetricDifference` and
    ... -/
def lib_reactivity_set_methods_installed : Req := .of "lib.reactivity.set.methods-installed"
    @SvelteStdlib.Pkg20StdlibReactivity01.set_methods_installed

/-- **lib.reactivity.date.constructor** (sec-sveltedate-constructor): `new SvelteDate(...values)` MUST accept the
    same arguments as `new Date(...values)` and create a date with the same time value. -/
def lib_reactivity_date_constructor : Req := .of "lib.reactivity.date.constructor"
    @SvelteStdlib.Pkg20StdlibReactivity05.constructor_reads

/-- **lib.reactivity.date.getter** (sec-sveltedate-reading): A reaction that called a reading method without
    arguments (for example `getHours()`) MUST re-run when the result of that method changes after its call (a
    change as defined above). -/
def lib_reactivity_date_getter : Req := .of "lib.reactivity.date.getter"
    (And.intro @SvelteStdlib.SDate.getter_exact
    (And.intro @SvelteStdlib.SDate.no_lost_change_host
    (And.intro @SvelteStdlib.SDate.refresh_some
    (And.intro @SvelteStdlib.SDate.hist_run
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity05.notified_exact
    @SvelteStdlib.Pkg20StdlibReactivity05.rerun_exact)))))

/-- **lib.reactivity.date.getter-isolated** (sec-sveltedate-reading): A reaction that only called reading methods
    without arguments MUST NOT re-run when writes change the time value but none of the results it read
    changes after its calls (for example `getHours()` after `setMinutes`, within the same ... -/
def lib_reactivity_date_getter_isolated : Req := .of "lib.reactivity.date.getter-isolated"
    (And.intro @SvelteStdlib.SDate.getter_exact
    (And.intro @SvelteStdlib.SDate.refresh_other
    (And.intro @SvelteStdlib.SDate.refresh_tver
    (And.intro @SvelteStdlib.SDate.refresh_time
    (And.intro @SvelteStdlib.SDate.refresh_some
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity05.notified_exact
    @SvelteStdlib.Pkg20StdlibReactivity05.rerun_exact))))))

/-- **lib.reactivity.date.getter-read-between** (sec-sveltedate-reading): When the writes made after a reaction
    called a reading method without arguments leave its result unchanged, the reaction MUST re-run if the
    method was called between the writes while its result differed (the call, also outside ... -/
def lib_reactivity_date_getter_read_between : Req := .of "lib.reactivity.date.getter-read-between"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity05.read_between_observed
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity05.notified_read_between
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity05.rerun_read_between
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity05.rerun_exact
    @SvelteStdlib.Pkg20StdlibReactivity05.notified_exact))))

/-- **lib.reactivity.date.getter-args** (sec-sveltedate-reading): A reaction that called a reading method with one
    or more arguments (for example `toLocaleDateString('en-US')`) MUST re-run whenever the time value changes. -/
def lib_reactivity_date_getter_args : Req := .of "lib.reactivity.date.getter-args"
    (And.intro @SvelteStdlib.SDate.getter_args
    (And.intro @SvelteStdlib.SDate.write_tver
    (And.intro @SvelteStdlib.SDate.tver_le_writes
    (And.intro @SvelteStdlib.SDate.refresh_tver
    (And.intro @SvelteStdlib.SDate.inv_step
    @SvelteStdlib.Pkg20StdlibReactivity05.rerun_exact)))))

/-- **lib.reactivity.date.coercion** (sec-sveltedate-reading): Converting a `SvelteDate` to a primitive (`+date`,
    `` `${date}` ``, `date + ''`) MUST be a reactive read, because `Date.prototype[@@toPrimitive]` calls the
    `valueOf` or `toString` method of the instance. -/
def lib_reactivity_date_coercion : Req := .of "lib.reactivity.date.coercion"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity05.shared_observed
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity05.coercion_result
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity05.coercion_rerun
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity05.rerun_exact
    @SvelteStdlib.Pkg20StdlibReactivity05.shared_fresh))))

/-- **lib.reactivity.date.shared** (sec-sveltedate-reading): The results of reading methods MUST be consistent
    between readers: a derived that first called a reading method, and other reactions that call it later,
    MUST all observe later writes, also after the reaction that first called the ... -/
def lib_reactivity_date_shared : Req := .of "lib.reactivity.date.shared"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity05.shared_observed
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity05.call_observed
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity05.shared_fresh
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity05.shared_call
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity05.shared_not_inert
    @SvelteStdlib.Pkg20StdlibReactivity05.rerun_exact)))))

/-- **lib.reactivity.date.setter-returns** (sec-sveltedate-writing): A writing method MUST return what the
    built-in method returns (the new time value). -/
def lib_reactivity_date_setter_returns : Req := .of "lib.reactivity.date.setter-returns"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity05.setter_observed
    @SvelteStdlib.Pkg20StdlibReactivity05.setter_returns)

/-- **lib.reactivity.date.setter-same** (sec-sveltedate-writing): A writing method that leaves a time value
    IsStrictlyEqual to the previous one MUST NOT re-run any reaction. A time value NaN is not IsStrictlyEqual
    to NaN, so a write that leaves a date invalid is a change ... -/
def lib_reactivity_date_setter_same : Req := .of "lib.reactivity.date.setter-same"
    @SvelteStdlib.SDate.setter_same

/-- **lib.reactivity.date.invalid** (sec-sveltedate-writing): Because time values are compared with
    IsStrictlyEqual, a write that leaves an invalid date invalid (time value NaN) is a change: the reactions
    that called `getTime()`, `valueOf()` or another reading method whose result is `NaN` ... -/
def lib_reactivity_date_invalid : Req := .of "lib.reactivity.date.invalid"
    (And.intro @SvelteStdlib.SDate.getter_exact
    (And.intro @SvelteStdlib.SDate.write_tver
    @SvelteStdlib.SDate.tver_le_writes))

/-- **lib.reactivity.date.methods-installed** (sec-sveltedate-lazy-methods): In the client variant, after a
    `SvelteDate` has been constructed, `SvelteDate.prototype` MUST have an own property for each reading and
    each writing method of `Date.prototype`, which is not the method of `Date.prototype`. -/
def lib_reactivity_date_methods_installed : Req := .of "lib.reactivity.date.methods-installed"
    @SvelteStdlib.Pkg20StdlibReactivity01.date_methods_installed

/-- **lib.reactivity.date.other-properties** (sec-sveltedate-lazy-methods): `SvelteDate.prototype.constructor`
    MUST be `SvelteDate` (so the `constructor` of an instance is `SvelteDate`), and
    `SvelteDate.prototype[@@toPrimitive]` MUST be the method of `Date.prototype`. Whether
    `SvelteDate.prototype` has ... -/
def lib_reactivity_date_other_properties : Req := .of "lib.reactivity.date.other-properties"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity01.date_other_properties
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity01.date_other_properties_server
    @SvelteStdlib.Pkg20StdlibReactivity01.date_sown))

/-- **lib.reactivity.url.constructor** (sec-svelteurl-constructor): `new SvelteURL(url, base)` MUST accept the
    same arguments as `new URL(url, base)`, including a `URL` or `SvelteURL` object as url, and MUST throw a
    `TypeError` when the URL cannot be parsed. -/
def lib_reactivity_url_constructor : Req := .of "lib.reactivity.url.constructor"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity02.url_constructor
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity02.url_object_arg
    @SvelteStdlib.Pkg20StdlibReactivity02.url_copy))

/-- **lib.reactivity.url.component** (sec-svelteurl-getters): A reaction that read one of the component getters
    MUST re-run when a write changes that component, and MUST NOT re-run when a write changes only other
    components. -/
def lib_reactivity_url_component : Req := .of "lib.reactivity.url.component"
    (And.intro @SvelteStdlib.FullURL.component_notified
    (And.intro @SvelteStdlib.FullURL.component_isolated
    (And.intro @SvelteStdlib.FullURL.no_lost_change
    (And.intro @SvelteStdlib.FullURL.params_to_url
    (And.intro @SvelteStdlib.R1920BReactM.machine_flush_seen
    @SvelteStdlib.FullURL.updateURL_linked)))))

/-- **lib.reactivity.url.composite** (sec-svelteurl-getters): A reaction that read `href`, `toString()` or
    `toJSON()` MUST re-run when any component changes; one that read `host` when the hostname or the port
    changes; one that read `origin` when the protocol, the hostname or the port ... -/
def lib_reactivity_url_composite : Req := .of "lib.reactivity.url.composite"
    (And.intro @SvelteStdlib.FullURL.Ext.composite_rerun
    (And.intro @SvelteStdlib.FullURL.Ext.composite_no_lost_change_x
    (And.intro @SvelteStdlib.FullURL.Ext.composite_first_kept
    (And.intro @SvelteStdlib.FullURL.Ext.xnotified_base
    (And.intro @SvelteStdlib.FullURL.component_notified
    @SvelteStdlib.FullURL.params_to_url)))))

/-- **lib.reactivity.url.search-params-identity** (sec-svelteurl-getters): `url.searchParams` MUST always return
    the same object, which is an instance of `SvelteURLSearchParams`. -/
def lib_reactivity_url_search_params_identity : Req := .of "lib.reactivity.url.search-params-identity"
    (And.intro @SvelteStdlib.ELIntURL.heap_inv
    @SvelteStdlib.R20URL.same_run)

/-- **lib.reactivity.url.set-same** (sec-svelteurl-setters): A setter that leaves a component unchanged (after the
    normalization performed by the built-in setter, for example `pathname = 'p'` when the pathname is `/p`)
    MUST NOT re-run the reactions that read that component. -/
def lib_reactivity_url_set_same : Req := .of "lib.reactivity.url.set-same"
    @SvelteStdlib.FullURL.component_notified

/-- **lib.reactivity.url.protocol-port** (sec-svelteurl-setters): Setting `protocol` to a scheme whose default
    port is the current port MUST re-run the reactions that read `port`. -/
def lib_reactivity_url_protocol_port : Req := .of "lib.reactivity.url.protocol-port"
    @SvelteStdlib.FullURL.protocol_port

/-- **lib.reactivity.url.url-to-params** (sec-svelteurl-setters): Setting `search` or `href` MUST replace the list
    of `url.searchParams` with the new query; the reactions that read `url.searchParams` MUST re-run if and
    only if the serialization of the list changed. -/
def lib_reactivity_url_url_to_params : Req := .of "lib.reactivity.url.url-to-params"
    @SvelteStdlib.FullURL.url_to_params

/-- **lib.reactivity.url.params-to-url** (sec-svelteurl-setters): A change of the list of `url.searchParams` by
    `append`, `delete`, `set` or `sort` MUST update the query of the URL (to the empty string when the list
    becomes empty) and re-run the reactions that read `search`, `href`, ... -/
def lib_reactivity_url_params_to_url : Req := .of "lib.reactivity.url.params-to-url"
    (And.intro @SvelteStdlib.FullURL.params_to_url
    (And.intro @SvelteStdlib.FullURL.updateURL_linked
    @SvelteStdlib.FullURL.Ext.composite_rerun))

/-- **lib.reactivity.params.constructor** (sec-svelteurlsearchparams-constructor): `new
    SvelteURLSearchParams(init)` MUST accept the same arguments as `new URLSearchParams(init)` (a string with
    or without a leading `?`, a sequence of pairs, a record, or nothing) and create the same list. -/
def lib_reactivity_params_constructor : Req := .of "lib.reactivity.params.constructor"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity02.params_constructor
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity02.params_forms
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity02.params_creates
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity02.init_string
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity02.init_nothing
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity02.init_sequence
    @SvelteStdlib.Pkg20StdlibReactivity02.init_record))))))

/-- **lib.reactivity.params.read** (sec-svelteurlsearchparams-reading): A reaction that called `get`, `getAll`,
    `has`, `keys`, `values`, `entries`, `forEach` or `toString`, read `size`, or iterated the instance MUST
    re-run when the list is changed by `append`, `delete`, `set` or `sort`. -/
def lib_reactivity_params_read : Req := .of "lib.reactivity.params.read"
    (And.intro @SvelteStdlib.FullURL.no_lost_change
    (And.intro @SvelteStdlib.FullURL.set_collapse
    @SvelteStdlib.R1920BReactM.machine_flush_seen))

/-- **lib.reactivity.params.no-change** (sec-svelteurlsearchparams-sort): `set(name, value)` when the values of
    `name` are already exactly « value », and `delete(name)` or `delete(name, value)` when no pair matches,
    MUST NOT re-run any reaction. -/
def lib_reactivity_params_no_change : Req := .of "lib.reactivity.params.no-change"
    @SvelteStdlib.FullURL.params_no_change

/-- **lib.reactivity.params.set-collapse** (sec-svelteurlsearchparams-sort): `set(name, value)` MUST notify when
    it changes the list of values of `name`, even when the values joined into one string are unchanged (for
    example from « "ab", "c" » to « "abc" »). -/
def lib_reactivity_params_set_collapse : Req := .of "lib.reactivity.params.set-collapse"
    @SvelteStdlib.FullURL.set_collapse

/-- **lib.reactivity.params.write-no-read** (sec-svelteurlsearchparams-sort): The writing methods MUST NOT read
    [[VersionSource]]: a reaction that only writes an instance does not depend on it. -/
def lib_reactivity_params_write_no_read : Req := .of "lib.reactivity.params.write-no-read"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity04.parWrite_no_read
    @SvelteStdlib.Pkg20StdlibReactivity04.write_no_dependency)

/-- **lib.reactivity.mediaquery.normalize** (sec-mediaquery-current): The constructor MUST pass to
    `window.matchMedia` the query wrapped in parentheses, unless it already contains a parenthesized part (as
    defined by step 1 of sec-normalizemediaquery: `()` is not one) or one of the words `all`, ... -/
def lib_reactivity_mediaquery_normalize : Req := .of "lib.reactivity.mediaquery.normalize"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity07.normalize_spec
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity07.normalize_unchanged
    @SvelteStdlib.Pkg20StdlibReactivity07.constructed))

/-- **lib.reactivity.mediaquery.construct** (sec-mediaquery-current): `window.matchMedia` MUST be called once, by
    the constructor. -/
def lib_reactivity_mediaquery_construct : Req := .of "lib.reactivity.mediaquery.construct"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity07.matchMedia_calls
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity07.construct_once
    @SvelteStdlib.Pkg20StdlibReactivity07.constructed))

/-- **lib.reactivity.mediaquery.current** (sec-mediaquery-current): `current` MUST return the `matches` property
    of the media query list, also outside a reaction. -/
def lib_reactivity_mediaquery_current : Req := .of "lib.reactivity.mediaquery.current"
    @SvelteStdlib.Pkg20StdlibReactivity07.current_matches

/-- **lib.reactivity.mediaquery.reactive** (sec-mediaquery-current): A reaction that read `current` MUST re-run
    when the media query list fires a `change` event, also when the event is fired during the run that read
    `current`. A derived that is being evaluated when the event is fired is excepted, ... -/
def lib_reactivity_mediaquery_reactive : Req := .of "lib.reactivity.mediaquery.reactive"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity07.change_reruns_effect
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity07.change_reruns_derived
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity07.event_reruns_effect
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity07.event_reruns_derived
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity07.change_reread_derived
    @SvelteStdlib.Pkg20StdlibReactivity07.event_reread_derived)))))

/-- **lib.reactivity.mediaquery.listener** (sec-mediaquery-current): The `change` listener MUST be added when the
    first reaction reads `current` and removed when no reaction depends on `current` any longer
    (lib.reactivity.subscriber.stop). -/
def lib_reactivity_mediaquery_listener : Req := .of "lib.reactivity.mediaquery.listener"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity07.one_listener
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity07.listener_added
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity07.listener_removed
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity07.listener_kept
    @SvelteStdlib.Pkg20StdlibReactivity07.listener_removed_derived))))

/-- **lib.reactivity.subscriber.untracked** (sec-createsubscriber-function): Calling *subscribe* while
    IsTrackingContext() is false MUST NOT call start and MUST NOT record a dependency. -/
def lib_reactivity_subscriber_untracked : Req := .of "lib.reactivity.subscriber.untracked"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity06.subscribe_untracked
    @SvelteStdlib.Pkg20StdlibReactivity06.active_none)

/-- **lib.reactivity.subscriber.start** (sec-createsubscriber-function): When *subscribe* is called in a reaction
    and no subscription is active, start MUST be called once, synchronously, with a single argument *update*.
    If start itself reads a derived that calls the same *subscribe*, directly or ... -/
def lib_reactivity_subscriber_start : Req := .of "lib.reactivity.subscriber.start"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity06.subscribe_starts
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity06.subscribe_starts_exactly_once
    @SvelteStdlib.Pkg20StdlibReactivity06.idle_count))

/-- **lib.reactivity.subscriber.shared** (sec-createsubscriber-function): While a subscription is active, further
    calls of *subscribe* (from the same or other reactions) MUST NOT call start again. -/
def lib_reactivity_subscriber_shared : Req := .of "lib.reactivity.subscriber.shared"
    (And.intro @SvelteStdlib.Subscriber.sub_start
    @SvelteStdlib.Subscriber.held_iff_active)

/-- **lib.reactivity.subscriber.update** (sec-createsubscriber-function): Calling *update* MUST re-run every
    reaction that called *subscribe* and is still connected, including an effect that is running and has
    already called *subscribe*. A derived that is being evaluated when *update* is called, and ... -/
def lib_reactivity_subscriber_update : Req := .of "lib.reactivity.subscriber.update"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity06.update_reruns_effect
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity06.update_before_subscribe_reruns
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity06.update_reruns_derived
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity06.update_in_evaluation_kept
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity06.reevaluation_cause
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity06.outdated
    @SvelteStdlib.Pkg20StdlibReactivity06.update_reread_derived))))))

/-- **lib.reactivity.subscriber.update-unsafe** (sec-createsubscriber-function): Calling *update* while a derived
    is evaluated in a runes component, outside `untrack`, MUST throw a runtime error with code
    `state_unsafe_mutation` (step 2.c.i.1.a, sec-checkmutation); inside `untrack` it MUST NOT throw, and MUST
    ... -/
def lib_reactivity_subscriber_update_unsafe : Req := .of "lib.reactivity.subscriber.update-unsafe"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity06.update_unsafe
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity06.update_safe
    @SvelteStdlib.Pkg20StdlibReactivity06.update_in_untrack))

/-- **lib.reactivity.subscriber.start-untracked** (sec-createsubscriber-function): Reads made by start MUST NOT
    become dependencies of the reaction that called *subscribe*. -/
def lib_reactivity_subscriber_start_untracked : Req := .of "lib.reactivity.subscriber.start-untracked"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity06.start_untracked
    @SvelteStdlib.Pkg20StdlibReactivity06.commit_dependencies)

/-- **lib.reactivity.subscriber.stop** (sec-createsubscriber-function): When every reaction that called
    *subscribe* has been destroyed, or has re-run without calling *subscribe*, the function returned by start
    (if any) MUST be called exactly once, after the synchronous execution that destroyed the ... -/
def lib_reactivity_subscriber_stop : Req := .of "lib.reactivity.subscriber.stop"
    (And.intro @SvelteStdlib.Subscriber.start_stop_alternate
    (And.intro @SvelteStdlib.Subscriber.stop_last
    (And.intro @SvelteStdlib.Subscriber.no_stop_while_alive
    (And.intro @SvelteStdlib.Subscriber.held_iff_active
    @SvelteStdlib.Subscriber.sub_start))))

/-- **lib.reactivity.subscriber.rerun** (sec-createsubscriber-function): A reaction that re-runs and calls
    *subscribe* again MUST keep the active subscription: neither the stop function nor start is called. -/
def lib_reactivity_subscriber_rerun : Req := .of "lib.reactivity.subscriber.rerun"
    @SvelteStdlib.Subscriber.rerun_keeps

/-- **lib.reactivity.subscriber.resubscribe-derived** (sec-createsubscriber-function): A derived that calls
    *subscribe* and was read while subscribed MUST be re-evaluated when it is read in a new subscription after
    the previous one stopped. -/
def lib_reactivity_subscriber_resubscribe_derived : Req := .of "lib.reactivity.subscriber.resubscribe-derived"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity06.resubscribe_reevaluates
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity06.resubscribe_program
    @SvelteStdlib.Pkg20StdlibReactivity06.read_outdated))

/-- **lib.window.exports** (sec-svelte-reactivity-window-exports): The module `svelte/reactivity/window` MUST
    export exactly the ten bindings of the table above, in both the client and the server environment. Each is
    an object with a property `current`. -/
def lib_window_exports : Req := .of "lib.window.exports"
    @SvelteStdlib.Pkg20StdlibReactivity01.window_exports

/-- **lib.window.value** (sec-svelte-reactivity-window-events): In a browser, `current` of each export MUST return
    the current value of the property named in the table, read when `current` is accessed, both inside and
    outside a reaction. -/
def lib_window_value : Req := .of "lib.window.value"
    @SvelteStdlib.Pkg20StdlibReactivity07.window_value

/-- **lib.window.scroll** (sec-svelte-reactivity-window-events): A reaction that read `scrollX.current` or
    `scrollY.current` MUST re-run when a `scroll` event is dispatched at `window`, and the listener MUST be
    removed once no reaction depends on it (lib.reactivity.subscriber.stop). -/
def lib_window_scroll : Req := .of "lib.window.scroll"
    (And.intro @SvelteStdlib.FullWindow.event_notifies
    (And.intro @SvelteStdlib.FullWindow.listening_iff
    (And.intro @SvelteStdlib.Subscriber.stop_last
    @SvelteStdlib.Subscriber.held_iff_active)))

/-- **lib.window.server** (sec-svelte-reactivity-window-server): When the module does not run in a browser,
    `current` of every export MUST be undefined, and no listener MUST be added. -/
def lib_window_server : Req := .of "lib.window.server"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity07.window_server
    @SvelteStdlib.Pkg20StdlibReactivity07.server_no_listener)

/-- **lib.window.resize** (sec-svelte-reactivity-window-events): A reaction that read `current` of `innerWidth`,
    `innerHeight`, `outerWidth` or `outerHeight` MUST re-run when a `resize` event is dispatched at `window`,
    and MUST NOT re-run on other events. -/
def lib_window_resize : Req := .of "lib.window.resize"
    @SvelteStdlib.FullWindow.event_notifies

/-- **lib.window.screen** (sec-svelte-reactivity-window-polled): While at least one reaction depends on
    `screenLeft.current` or `screenTop.current`, the implementation MUST compare the property with its
    previous value once per animation frame and re-run those reactions when it differs; once no ... -/
def lib_window_screen : Req := .of "lib.window.screen"
    @SvelteStdlib.FullWindow.frame_notifies

/-- **lib.window.online** (sec-svelte-reactivity-window-events): A reaction that read `online.current` MUST re-run
    when an `online` or an `offline` event is dispatched at `window`. -/
def lib_window_online : Req := .of "lib.window.online"
    @SvelteStdlib.FullWindow.event_notifies

/-- **lib.window.dpr** (sec-devicepixelratio-current): A reaction that read `devicePixelRatio.current` MUST re-run
    when the media query list for `(resolution: Xdppx)`, where X is the ratio at the time the list was
    created, fires a `change` event and `window.devicePixelRatio` then ... -/
def lib_window_dpr : Req := .of "lib.window.dpr"
    @SvelteStdlib.FullWindow.dpr_follows

/-- **lib.store.tostore.server** (sec-store-tostore): In the server variant, the value delivered to subscribers
    MUST be the value get returned when `toStore` was called; `set` and `update` MUST call the set argument. -/
def lib_store_tostore_server : Req := .of "lib.store.tostore.server"
    @SvelteStdlib.FullStore.tostore_server

/-- **lib.store.fromstore.server** (sec-fromstoreobject): In the server variant, every read of `current` MUST
    return `get(store)`. -/
def lib_store_fromstore_server : Req := .of "lib.store.fromstore.server"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity08.From.current_is_get
    @SvelteStdlib.Pkg20StdlibReactivity08.From.get_spec)

/-- **lib.reactivity.variants.server-builtins** (sec-stdlib-reactivity-variants): In the server variant,
    `SvelteMap`, `SvelteSet`, `SvelteDate`, `SvelteURL` and `SvelteURLSearchParams` MUST construct objects
    that behave as instances of `Map`, `Set`, `Date`, `URL` and `URLSearchParams` respectively ... -/
def lib_reactivity_variants_server_builtins : Req := .of "lib.reactivity.variants.server-builtins"
    (And.intro @SvelteStdlib.Pkg20StdlibReactivity01.server_program
    @SvelteStdlib.Pkg20StdlibReactivity01.server_builtins)

/-- **lib.reactivity.mediaquery.server** (sec-mediaquery-current): In the server variant, `current` MUST be the
    fallback argument, or false when it is undefined. -/
def lib_reactivity_mediaquery_server : Req := .of "lib.reactivity.mediaquery.server"
    @SvelteStdlib.Pkg20StdlibReactivity07.mediaquery_server

/-- **lib.reactivity.subscriber.server** (sec-createsubscriber-function): In the server variant, *subscribe* MUST
    NOT call start. -/
def lib_reactivity_subscriber_server : Req := .of "lib.reactivity.subscriber.server"
    @SvelteStdlib.Pkg20StdlibReactivity06.server_never_starts

end SvelteElements.Pkg00Front18.Reqs
