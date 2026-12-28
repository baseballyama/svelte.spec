/-
  Annex D.12 (SvelteElements), work package 00-front-18: the requirements that specify the behavior of the
  exports of the other modules of the standard library
  (conformance.runtime.exports). Each definition is a requirement of a clause: its id, the
  conjunction of the theorems that prove it on the model of the function, and the proof. The statement is that
  of the theorems, so it changes and must be proved again when a model changes. `behaviour` in
  Pkg00Front18.lean gives them to the bindings of the runtimes.
  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-pkg-00-front-18).
-/
import SvelteElements.Pkg00Front18Req
import SvelteReactivity.Pkg21StdlibMotion14Flush
import SvelteReactivity.Pkg21StdlibMotion14Life
import SvelteReactivity.Pkg21StdlibMotion14Reqs
import SvelteReactivity.Pkg21StdlibMotion14Settled
import SvelteRender.ActionOrder
import SvelteRender.BindEventsDispatch
import SvelteRender.Pkg12Events05Reqs
import SvelteRender.Pkg14ElementDirectives08Reqs
import SvelteRender.Pkg21StdlibMotion03Decls
import SvelteRender.Pkg21StdlibMotion03Proofs
import SvelteRender.Pkg21StdlibMotion03Unit
import SvelteRender.Pkg21StdlibMotion04Proofs
import SvelteRender.Pkg21StdlibMotion04Warning
import SvelteRender.Pkg21StdlibMotion05FlipProofs
import SvelteRender.Pkg21StdlibMotion05Proofs
import SvelteRender.Pkg21StdlibMotion06Flush
import SvelteRender.Pkg21StdlibMotion06Stops
import SvelteRender.Pkg21StdlibMotion06Styles
import SvelteRender.Pkg21StdlibMotion06Theorems
import SvelteRender.Pkg21StdlibMotion06Trace
import SvelteRender.Pkg21StdlibMotion13Exact
import SvelteRender.Pkg21StdlibMotion13Order
import SvelteRender.Pkg21StdlibMotion13Reqs
import SvelteRender.Pkg21StdlibMotion14
import SvelteRender.Rows1112Throw
import SvelteStdlib.FullInterpProofs
import SvelteStdlib.FullShapeProofs
import SvelteStdlib.FullSpring
import SvelteStdlib.FullSpringProofs
import SvelteStdlib.Pkg21StdlibMotion01
import SvelteStdlib.Pkg21StdlibMotion01Bounce
import SvelteStdlib.Pkg21StdlibMotion01Exact
import SvelteStdlib.Pkg21StdlibMotion02Modules
import SvelteStdlib.Pkg21StdlibMotion02Proofs
import SvelteStdlib.Pkg21StdlibMotion07Frames
import SvelteStdlib.Pkg21StdlibMotion07Proofs
import SvelteStdlib.Pkg21StdlibMotion07Reads
import SvelteStdlib.Pkg21StdlibMotion07Zero
import SvelteStdlib.Pkg21StdlibMotion08Proofs
import SvelteStdlib.Pkg21StdlibMotion09Audit
import SvelteStdlib.Pkg21StdlibMotion09Delay
import SvelteStdlib.Pkg21StdlibMotion09Frames
import SvelteStdlib.Pkg21StdlibMotion09Options
import SvelteStdlib.Pkg21StdlibMotion09Proofs
import SvelteStdlib.Pkg21StdlibMotion09Reqs
import SvelteStdlib.Pkg21StdlibMotion10Proofs
import SvelteStdlib.Pkg21StdlibMotion10Tween
import SvelteStdlib.Pkg21StdlibMotion11Audit
import SvelteStdlib.Pkg21StdlibMotion11Class
import SvelteStdlib.Pkg21StdlibMotion11Frames
import SvelteStdlib.Pkg21StdlibMotion11Reqs
import SvelteStdlib.Pkg21StdlibMotion11Store
import SvelteStdlib.Pkg21StdlibMotion11TweenedAudit
import SvelteStdlib.Pkg21StdlibMotion11TweenedInv
import SvelteStdlib.Pkg21StdlibMotion11TweenedReqs
import SvelteStdlib.Pkg21StdlibMotion12Derived
import SvelteStdlib.Pkg21StdlibMotion12Expr
import SvelteStdlib.Pkg21StdlibMotion12Of
import SvelteStdlib.Pkg21StdlibMotion12React
import SvelteStdlib.Pkg21StdlibMotion12Reqs
import SvelteStdlib.Pkg21StdlibMotion12Server
import SvelteStdlib.Pkg21StdlibMotion12Unsafe
import SvelteStdlib.Pkg21StdlibMotion15Kept
import SvelteStdlib.Pkg21StdlibMotion15Reqs

namespace SvelteElements.Pkg00Front18.Reqs

/-- **lib.motion.exports** (sec-svelte-motion): The module `svelte/motion` MUST export `Spring`, `Tween`,
    `spring`, `tweened` and `prefersReducedMotion`. -/
def lib_motion_exports : Req := .of "lib.motion.exports"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion02.motion_exports
    @SvelteStdlib.Pkg21StdlibMotion02.depth_suffices)

/-- **lib.motion.unsafe-mutation** (sec-svelte-motion): In runes mode, on the client, calling `set` on a `Spring`
    or `Tween` that was not created during the current evaluation of a derived, from inside that evaluation
    and outside `untrack`, MUST throw a runtime error with code ... -/
def lib_motion_unsafe_mutation : Req := .of "lib.motion.unsafe-mutation"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.spring_set_unsafe
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.tween_set_unsafe
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.spring_set_inner
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.tween_set_inner
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.spring_set_untracked
    @SvelteStdlib.Pkg21StdlibMotion12.tween_set_untracked)))))

/-- **lib.motion.unsafe-mutation.accessors** (sec-svelte-motion): In runes mode, on the client, assigning
    `target`, `stiffness`, `damping` or `precision` of a `Spring`, or `target` of a `Tween`, that was not
    created during the current evaluation of a derived, from inside that evaluation and ... -/
def lib_motion_unsafe_mutation_accessors : Req := .of "lib.motion.unsafe-mutation.accessors"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.spring_assign_unsafe
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.tween_assign_unsafe
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.spring_assign_untracked
    @SvelteStdlib.Pkg21StdlibMotion12.tween_set_untracked)))

/-- **lib.motion.unsafe-mutation.server** (sec-svelte-motion): On the server, calling `set` on a `Spring` or
    `Tween`, or assigning one of the accessor properties above, while a derived is evaluated MUST NOT throw,
    whichever object it is called on; the write takes effect as it would outside ... -/
def lib_motion_unsafe_mutation_server : Req := .of "lib.motion.unsafe-mutation.server"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.spring_set_server
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.tween_set_server
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.spring_assign_server
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.tween_assign_server
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.spring_instant_server
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.spring_set_outside
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.tween_set_outside
    @SvelteStdlib.Pkg21StdlibMotion12.spring_assign_outside)))))))

/-- **lib.motion.spring.defaults** (sec-spring-constructor): A new `Spring` MUST have `current` and `target` equal
    to the constructor's first argument, `stiffness` `0.15`, `damping` `0.8` and `precision` `0.01`. -/
def lib_motion_spring_defaults : Req := .of "lib.motion.spring.defaults"
    @SvelteStdlib.Pkg21StdlibMotion07.spring_defaults

/-- **lib.motion.spring.options** (sec-spring-constructor): The options `stiffness`, `damping` and `precision`
    MUST be used when they are Numbers and ignored otherwise; `stiffness` and `damping` MUST be clamped to the
    interval from 0 to 1, and `precision` MUST NOT be clamped. -/
def lib_motion_spring_options : Req := .of "lib.motion.spring.options"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion07.spring_options
    @SvelteStdlib.Pkg21StdlibMotion07.clamp_spec)

/-- **lib.motion.spring.accessors** (sec-spring-accessors): Assigning `stiffness` or `damping` MUST store the
    value clamped to the interval from 0 to 1; assigning `precision` MUST store the value as given. -/
def lib_motion_spring_accessors : Req := .of "lib.motion.spring.accessors"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion07.spring_accessors
    @SvelteStdlib.Pkg21StdlibMotion07.clamp_spec)

/-- **lib.motion.spring.current-readonly** (sec-spring-accessors): `current` MUST be an accessor property without
    a setter: assigning it in strict mode code throws a `TypeError` and does not change the value. -/
def lib_motion_spring_current_readonly : Req := .of "lib.motion.spring.current-readonly"
    @SvelteStdlib.Pkg21StdlibMotion07.spring_current_readonly

/-- **lib.motion.spring.target-setter** (sec-spring-accessors): Assigning `target` MUST behave as calling `set`
    with the assigned value and no options. -/
def lib_motion_spring_target_setter : Req := .of "lib.motion.spring.target-setter"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion07.spring_target_setter
    @SvelteStdlib.Pkg21StdlibMotion07.spring_target_assigned)

/-- **lib.motion.spring.reactive** (sec-spring-accessors): Reading `current`, `target`, `stiffness`, `damping` or
    `precision` in a reaction MUST make the reaction depend on the corresponding source: in runes mode and in
    an unmarked legacy component (sec-legacy-template-expressions), a ... -/
def lib_motion_spring_reactive : Req := .of "lib.motion.spring.reactive"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.spring_get_depends
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.changed_reruns
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.tag_shows
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.spring_template
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.frame_template
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.expr_shows
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.expr_template
    @SvelteStdlib.Pkg21StdlibMotion12.expr_current_derived)))))))

/-- **lib.motion.spring.set-options** (sec-spring-set): `set` MUST read only the options `instant` and
    `preserveMomentum`, and MUST treat `null` options as no options: a `set` with the option `hard` or `soft`,
    a `set` with `null` options, and a `set` on a `Spring` whose `stiffness` ... -/
def lib_motion_spring_set_options : Req := .of "lib.motion.spring.set-options"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion07.spring_set_options
    @SvelteStdlib.Pkg21StdlibMotion07.spring_set_reads)

/-- **lib.motion.spring.set-target** (sec-spring-requirements): `set` MUST set `target` synchronously; unless the
    set is instant, `current` MUST NOT change before the next animation frame. -/
def lib_motion_spring_set_target : Req := .of "lib.motion.spring.set-target"
    @SvelteStdlib.Pkg21StdlibMotion07.spring_set_target

/-- **lib.motion.spring.instant** (sec-spring-requirements): When `set` is called with an options object whose
    `instant` property is truthy, `target` and `current` MUST both be set to the value synchronously, any
    running animation MUST stop, and the returned promise MUST be already ... -/
def lib_motion_spring_instant : Req := .of "lib.motion.spring.instant"
    @SvelteStdlib.Pkg21StdlibMotion07.spring_instant

/-- **lib.motion.spring.undefined-current** (sec-spring-requirements): When `current` is `undefined`, `set` MUST
    behave as an instant set. -/
def lib_motion_spring_undefined_current : Req := .of "lib.motion.spring.undefined-current"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion08.spring_undefined_current
    @SvelteStdlib.Pkg21StdlibMotion08.spring_undefined_current_target)

/-- **lib.motion.spring.step** (sec-spring-requirements): In each animation frame while the spring is moving,
    `current` MUST become the result of SpringStep with the time step computed from the current time and the
    time of the previous frame (or of the `set` that started the animation, ... -/
def lib_motion_spring_step : Req := .of "lib.motion.spring.step"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion07.spring_step
    (And.intro @SvelteStdlib.Pkg21StdlibMotion07.since_exists
    @SvelteStdlib.Pkg21StdlibMotion07.since_fields))

/-- **lib.motion.spring.dt-clamp** (sec-spring-requirements): The elapsed time used for a frame MUST be at most
    1000/30 milliseconds, however long the time since the previous frame. -/
def lib_motion_spring_dt_clamp : Req := .of "lib.motion.spring.dt-clamp"
    @SvelteStdlib.Pkg21StdlibMotion07.spring_dt_clamp

/-- **lib.motion.spring.dt-zero** (sec-spring-requirements): When a frame runs at the same time as the previous
    frame (a time step of 0), the velocity MUST be computed with a time step of 1/60 and, if the sum of the
    velocity and the acceleration is finite, the step *d* MUST be 0: the value ... -/
def lib_motion_spring_dt_zero : Req := .of "lib.motion.spring.dt-zero"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion07.spring_dt_zero_finite
    (And.intro @SvelteStdlib.Pkg21StdlibMotion07.stepD_dt_zero
    (And.intro @SvelteStdlib.Pkg21StdlibMotion07.spring_dt_zero
    @SvelteStdlib.Pkg21StdlibMotion07.stepV_comp)))

/-- **lib.motion.spring.settle** (sec-spring-requirements): When both the movement of a frame and the distance to
    the target are smaller than `precision`, the animation MUST stop and `current` MUST become the target: for
    a Number or a Date object, the target value itself (the same value, ... -/
def lib_motion_spring_settle : Req := .of "lib.motion.spring.settle"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion08.spring_settle_iff
    @SvelteStdlib.Pkg21StdlibMotion08.spring_settle)

/-- **lib.motion.spring.continue** (sec-spring-requirements): Calling `set` while the spring is moving MUST NOT
    restart the animation: the next frame continues from the current value with the current velocity (computed
    from the value before the last frame) towards the new target. -/
def lib_motion_spring_continue : Req := .of "lib.motion.spring.continue"
    @SvelteStdlib.Pkg21StdlibMotion07.spring_continue

/-- **lib.motion.spring.live-params** (sec-spring-requirements): Changes to `stiffness`, `damping` and `precision`
    while the spring is moving MUST apply from the next frame. -/
def lib_motion_spring_live_params : Req := .of "lib.motion.spring.live-params"
    @SvelteStdlib.Pkg21StdlibMotion07.spring_live_params

/-- **lib.motion.spring.compound** (sec-spring-requirements): Arrays MUST be animated element by element and
    objects property by property (recursively), with the same time step for all components; the spring settles
    when every component has settled, and a settled component takes the target ... -/
def lib_motion_spring_compound : Req := .of "lib.motion.spring.compound"
    @SvelteStdlib.Pkg21StdlibMotion08.spring_compound

/-- **lib.motion.spring.shape** (sec-spring-requirements): The shape of the target decides the shape of `current`:
    in the first frame, an array element or object property that the current value does not have MUST get the
    value of the target, and one that the target does not have MUST be ... -/
def lib_motion_spring_shape : Req := .of "lib.motion.spring.shape"
    (And.intro @SvelteStdlib.FullShape.vframe_arr
    (And.intro @SvelteStdlib.FullShape.vframe_obj
    (And.intro @SvelteStdlib.FullShape.stepArr_get
    @SvelteStdlib.FullShape.stepObj_get)))

/-- **lib.motion.spring.date** (sec-spring-requirements): A Date value MUST be animated by its time value, and
    every frame that does not settle MUST produce a new Date object. -/
def lib_motion_spring_date : Req := .of "lib.motion.spring.date"
    @SvelteStdlib.Pkg21StdlibMotion08.spring_date

/-- **lib.motion.spring.invalid-type** (sec-spring-requirements): When the current value (or a component of it
    that the target has too, lib.motion.spring.shape) is not a Number, a Date object, an Array or an object
    (in particular when it is a String, a Boolean or a function), the frame MUST ... -/
def lib_motion_spring_invalid_type : Req := .of "lib.motion.spring.invalid-type"
    @SvelteStdlib.Pkg21StdlibMotion08.spring_invalid_type

/-- **lib.motion.spring.promise** (sec-spring-requirements): The promise returned by a `set` that starts or
    continues an animation MUST be resolved after the frame in which the spring settles, provided no other
    `set` has been called in the meantime. -/
def lib_motion_spring_promise : Req := .of "lib.motion.spring.promise"
    @SvelteStdlib.Pkg21StdlibMotion07.spring_promise

/-- **lib.motion.spring.promise-reject** (sec-spring-requirements): When `set` is called again, the promise
    returned by the previous `set` (if it is not settled yet) MUST be rejected with an `Error`. -/
def lib_motion_spring_promise_reject : Req := .of "lib.motion.spring.promise-reject"
    @SvelteStdlib.Pkg21StdlibMotion07.spring_promise_reject

/-- **lib.motion.spring.momentum** (sec-spring-requirements): When `set` is called with a truthy
    `preserveMomentum` option *m*, whether or not an animation is running, the inverse mass MUST be 0 and MUST
    then increase by `1000 / (m * 60)` before each frame (up to 1), so that during the ... -/
def lib_motion_spring_momentum : Req := .of "lib.motion.spring.momentum"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion07.spring_momentum
    (And.intro @SvelteStdlib.Pkg21StdlibMotion07.recover_spec
    (And.intro @SvelteStdlib.Pkg21StdlibMotion07.step_deviation
    (And.intro @SvelteStdlib.FullSpring.momentum_recovers
    @SvelteStdlib.FullSpring.spring_inertial))))

/-- **lib.motion.spring.momentum-persist** (sec-spring-requirements): The momentum given by the last `set` with a
    truthy `preserveMomentum` option, and the inverse mass reached so far, MUST be kept by the `Spring` for
    later calls: an instant `set` resets neither, and a later `set` without ... -/
def lib_motion_spring_momentum_persist : Req := .of "lib.motion.spring.momentum-persist"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion07.spring_momentum_persist
    @SvelteStdlib.Pkg21StdlibMotion07.momentum_frames)

/-- **lib.motion.spring.of** (sec-spring-of): `Spring.of(fn)` MUST return a `Spring` whose initial value is the
    value of `fn()`, and whose `target` MUST be set (with `set`) to the new value of `fn()` whenever a signal
    read by `fn` changes, until the effect that was active ... -/
def lib_motion_spring_of : Req := .of "lib.motion.spring.of"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.spring_of_call
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.spring_of_initial
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.of_last
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.of_current
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.of_reruns
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.of_current_derived
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.of_ends
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.dead_never_runs
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.kill_under
    @SvelteStdlib.Pkg21StdlibMotion12.of_current_expr)))))))))

/-- **lib.motion.spring.of-options** (sec-spring-of): The options passed to `Spring.of` MUST be used as the
    constructor options. -/
def lib_motion_spring_of_options : Req := .of "lib.motion.spring.of-options"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.spring_of_call
    @SvelteStdlib.Pkg21StdlibMotion12.spring_of_initial)

/-- **lib.motion.frame.next-frame** (sec-abortframetask): The callback of a frame task MUST NOT be called
    synchronously by the operation that creates the task: unless it is aborted before
    (lib.motion.frame.abort), it is first called in the next animation frame, with the current time of ... -/
def lib_motion_frame_next_frame : Req := .of "lib.motion.frame.next-frame"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion09.frame_next_frame
    (And.intro @SvelteStdlib.Pkg21StdlibMotion09.frame_calls
    (And.intro @SvelteStdlib.Pkg21StdlibMotion09.tween_next_frame
    @SvelteStdlib.Pkg21StdlibMotion09.tween_set_target)))

/-- **lib.motion.frame.abort** (sec-abortframetask): The callback of an aborted frame task MUST NOT be called
    again, and its promise MUST NOT be settled. -/
def lib_motion_frame_abort : Req := .of "lib.motion.frame.abort"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion09.frame_abort
    (And.intro @SvelteStdlib.Pkg21StdlibMotion09.frame_abort_callback
    (And.intro @SvelteStdlib.Pkg21StdlibMotion09.stopped_forever
    @SvelteStdlib.Pkg21StdlibMotion09.tween_stopped)))

/-- **lib.motion.tween.defaults** (sec-tween-set): A new `Tween` MUST have `current` and `target` equal to the
    constructor's first argument, and its movements MUST use `delay` 0, `duration` 400, the identity easing
    and GetInterpolator unless options say otherwise. -/
def lib_motion_tween_defaults : Req := .of "lib.motion.tween.defaults"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion09.tween_defaults
    (And.intro @SvelteStdlib.Pkg21StdlibMotion09.default_moves
    (And.intro @SvelteStdlib.Pkg21StdlibMotion09.tween_defaults_run
    @SvelteStdlib.Pkg21StdlibMotion09.tween_numbers)))

/-- **lib.motion.tween.options-merge** (sec-tween-set): The options passed to `set` MUST take precedence over the
    options passed to the constructor, option by option; the constructor's options object MUST be read at each
    `set`, so later changes to it apply to later calls. -/
def lib_motion_tween_options_merge : Req := .of "lib.motion.tween.options-merge"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion09.tween_options_merge
    (And.intro @SvelteStdlib.Pkg21StdlibMotion09.merge_eq
    @SvelteStdlib.Pkg21StdlibMotion09.get_spread))

/-- **lib.motion.tween.set-target** (sec-tween-set): `set` MUST set `target` synchronously; unless the duration is
    0 or lib.motion.tween.nullish-current applies, `current` MUST NOT change before the next animation frame. -/
def lib_motion_tween_set_target : Req := .of "lib.motion.tween.set-target"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion09.tween_set_target
    @SvelteStdlib.Pkg21StdlibMotion09.tween_duration_zero)

/-- **lib.motion.tween.nullish-current** (sec-tween-set): When `current` is `null` or `undefined` and no
    `interpolate` option is in effect, `set` MUST behave as for a duration of 0. With an `interpolate` option
    the movement runs as usual, and the interpolator is called with the nullish ... -/
def lib_motion_tween_nullish_current : Req := .of "lib.motion.tween.nullish-current"
    (And.intro @SvelteStdlib.FullShape.tset_nullish
    @SvelteStdlib.FullShape.tset_custom)

/-- **lib.motion.tween.frames** (sec-tween-set): In each animation frame at time *now* from the start time (the
    time of `set` plus `delay`) up to the start time plus the duration, as long as the movement has not been
    stopped (lib.motion.tween.supersede, ... -/
def lib_motion_tween_frames : Req := .of "lib.motion.tween.frames"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion09.tween_frames
    (And.intro @SvelteStdlib.Pkg21StdlibMotion09.tween_frame
    (And.intro @SvelteStdlib.Pkg21StdlibMotion09.tween_alone
    (And.intro @SvelteStdlib.Pkg21StdlibMotion09.waits_run
    (And.intro @SvelteStdlib.Pkg21StdlibMotion09.tween_continues
    (And.intro @SvelteStdlib.Pkg21StdlibMotion09.fits_frame
    @SvelteStdlib.Pkg21StdlibMotion09.tween_numbers))))))

/-- **lib.motion.tween.end** (sec-tween-set): In the first animation frame at a time more than the duration after
    the start time, if the movement has not been stopped, `current` MUST be set to the target value itself and
    the promise returned by `set` MUST then be resolved. -/
def lib_motion_tween_end : Req := .of "lib.motion.tween.end"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion09.tween_end
    (And.intro @SvelteStdlib.Pkg21StdlibMotion09.resolved_by_end
    (And.intro @SvelteStdlib.Pkg21StdlibMotion09.tween_alone
    (And.intro @SvelteStdlib.Pkg21StdlibMotion09.tween_continues
    @SvelteStdlib.Pkg21StdlibMotion09.fits_frame))))

/-- **lib.motion.tween.duration-zero** (sec-tween-set): When the duration (after merging options) is 0, `set` MUST
    set `current` synchronously, stop every movement started by an earlier `set` (running, or waiting for its
    delay), and return an already resolved promise; the promise ... -/
def lib_motion_tween_duration_zero : Req := .of "lib.motion.tween.duration-zero"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion09.tween_duration_zero
    @SvelteStdlib.Pkg21StdlibMotion09.idle_run)

/-- **lib.motion.tween.duration-fn** (sec-tween-set): When `duration` is a function, it MUST be called when the
    movement starts (at the first frame at or after the start time), with the value of `current` at that time
    and the target, and its result used as the duration. -/
def lib_motion_tween_duration_fn : Req := .of "lib.motion.tween.duration-fn"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion09.tween_duration_fn
    (And.intro @SvelteStdlib.Pkg21StdlibMotion09.tween_frames
    @SvelteStdlib.Pkg21StdlibMotion09.tween_starts))

/-- **lib.motion.tween.delay** (sec-tween-set): During the delay, `current` MUST NOT be changed by the new
    movement, and a movement started by a previous `set` MUST continue until the new movement starts. -/
def lib_motion_tween_delay : Req := .of "lib.motion.tween.delay"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion09.tween_delay
    (And.intro @SvelteStdlib.Pkg21StdlibMotion09.waits_run
    @SvelteStdlib.Pkg21StdlibMotion09.tween_continues))

/-- **lib.motion.tween.supersede** (sec-tween-set): When a movement starts, every movement started by an earlier
    `set` (running, or waiting for its delay) MUST stop; the promises of those earlier `set` calls MUST never
    be settled. -/
def lib_motion_tween_supersede : Req := .of "lib.motion.tween.supersede"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion09.tween_supersede
    (And.intro @SvelteStdlib.Pkg21StdlibMotion09.tween_frame
    (And.intro @SvelteStdlib.Pkg21StdlibMotion09.tween_stopped
    @SvelteStdlib.Pkg21StdlibMotion09.tween_started_supersedes)))

/-- **lib.motion.tween.interpolate-option** (sec-tween-set): The `interpolate` option MUST be called with the
    value of `current` and the target when the movement starts, and the function it returns MUST be called
    with the eased time fraction in each frame. -/
def lib_motion_tween_interpolate_option : Req := .of "lib.motion.tween.interpolate-option"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion09.tween_interpolate_option
    (And.intro @SvelteStdlib.Pkg21StdlibMotion09.tween_frames
    @SvelteStdlib.Pkg21StdlibMotion09.tween_starts))

/-- **lib.motion.tween.current-readonly** (sec-tween-set): `current` MUST be an accessor property without a
    setter. -/
def lib_motion_tween_current_readonly : Req := .of "lib.motion.tween.current-readonly"
    @SvelteStdlib.Pkg21StdlibMotion09.tween_current_readonly

/-- **lib.motion.tween.target-setter** (sec-tween-set): Assigning `target` MUST behave as calling `set` with the
    assigned value and no options. -/
def lib_motion_tween_target_setter : Req := .of "lib.motion.tween.target-setter"
    @SvelteStdlib.Pkg21StdlibMotion09.tween_target_setter

/-- **lib.motion.tween.reactive** (sec-tween-set): Reading `current` or `target` in a reaction MUST make the
    reaction depend on it: in runes mode and in an unmarked legacy component
    (sec-legacy-template-expressions), a template expression that reads `tween.current` is updated ... -/
def lib_motion_tween_reactive : Req := .of "lib.motion.tween.reactive"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.tween_get_depends
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.changed_reruns
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.tag_shows
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.tween_template
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.frame_template
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.expr_shows
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.expr_template
    @SvelteStdlib.Pkg21StdlibMotion12.expr_current_derived)))))))

/-- **lib.motion.tween.of** (sec-tween-of): `Tween.of(fn, options)` MUST return a `Tween` with the given options
    whose initial value is the value of `fn()`, and whose `target` MUST be set (with `set`) to the new value
    of `fn()` whenever a signal read by `fn` changes, until ... -/
def lib_motion_tween_of : Req := .of "lib.motion.tween.of"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.tween_of_call
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.tween_of_initial
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.of_last
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.of_current
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.of_reruns
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.of_current_derived
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.of_ends
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.dead_never_runs
    (And.intro @SvelteStdlib.Pkg21StdlibMotion12.kill_under
    @SvelteStdlib.Pkg21StdlibMotion12.of_current_expr)))))))))

/-- **lib.motion.interpolate.number** (sec-getinterpolator): Two Numbers to which lib.motion.interpolate.same does
    not apply MUST be interpolated linearly: `a + t * (b - a)`. -/
def lib_motion_interpolate_number : Req := .of "lib.motion.interpolate.number"
    @SvelteStdlib.Pkg21StdlibMotion10.interpolate_number

/-- **lib.motion.interpolate.same** (sec-getinterpolator): When the two values are the same value
    (IsStrictlyEqual), or the first is NaN, the interpolator MUST return the first value for every *t*. This
    rule takes precedence over the others of this list: NaN and a String do not throw, ... -/
def lib_motion_interpolate_same : Req := .of "lib.motion.interpolate.same"
    @SvelteStdlib.Pkg21StdlibMotion10.interpolate_same

/-- **lib.motion.interpolate.date** (sec-getinterpolator): Two Date objects MUST be interpolated by time value,
    producing a new Date object for each *t*. -/
def lib_motion_interpolate_date : Req := .of "lib.motion.interpolate.date"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion10.interpolate_date
    @SvelteStdlib.Pkg21StdlibMotion10.interpolate_new_each)

/-- **lib.motion.interpolate.array** (sec-getinterpolator): Arrays MUST be interpolated element by element over
    the indices of the second array, producing a new Array for each *t*. -/
def lib_motion_interpolate_array : Req := .of "lib.motion.interpolate.array"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion10.interpolate_array
    @SvelteStdlib.Pkg21StdlibMotion10.interpolate_new_each)

/-- **lib.motion.interpolate.object** (sec-getinterpolator): Objects MUST be interpolated property by property
    over the own enumerable string keys of the second object, producing a new object for each *t*. -/
def lib_motion_interpolate_object : Req := .of "lib.motion.interpolate.object"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion10.interpolate_object
    @SvelteStdlib.Pkg21StdlibMotion10.interpolate_new_each)

/-- **lib.motion.interpolate.snap** (sec-getinterpolator): Values of other types (strings, booleans, ...) that are
    not the same MUST NOT be interpolated: the interpolator returns the second value for every *t*, so the
    current value jumps to the target at the first frame of the movement. -/
def lib_motion_interpolate_snap : Req := .of "lib.motion.interpolate.snap"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion10.interpolate_snap
    (And.intro @SvelteStdlib.Pkg21StdlibMotion10.set_task
    (And.intro @SvelteStdlib.Pkg21StdlibMotion10.start_snap
    (And.intro @SvelteStdlib.Pkg21StdlibMotion10.tween_snap
    @SvelteStdlib.Pkg21StdlibMotion10.tween_first))))

/-- **lib.motion.interpolate.type-mismatch** (sec-getinterpolator): When the first value is neither `undefined`,
    `null` nor NaN and the types of the two values differ (by `typeof`, or one is an Array and the other is
    not), GetInterpolator MUST throw an `Error`; for a tween, it is thrown from the ... -/
def lib_motion_interpolate_type_mismatch : Req := .of "lib.motion.interpolate.type-mismatch"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion10.interpolate_type_mismatch
    (And.intro @SvelteStdlib.Pkg21StdlibMotion10.interpolate_throws
    (And.intro @SvelteStdlib.Pkg21StdlibMotion10.tween_throws
    @SvelteStdlib.Pkg21StdlibMotion10.tween_frame_throws)))

/-- **lib.motion.interpolate.null** (sec-getinterpolator): When the first value is an object and the second is
    `null`, GetInterpolator MUST throw an `Error`. -/
def lib_motion_interpolate_null : Req := .of "lib.motion.interpolate.null"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion10.interpolate_null
    (And.intro @SvelteStdlib.Pkg21StdlibMotion10.interpolate_throws
    @SvelteStdlib.Pkg21StdlibMotion10.tween_throws))

/-- **lib.motion.interpolate.new-entries** (sec-getinterpolator): An element of the second array, or a property of
    the second object, that the first value does not have, or whose value there is `undefined` or `null`, MUST
    have its target value for every *t*, while the other entries are ... -/
def lib_motion_interpolate_new_entries : Req := .of "lib.motion.interpolate.new-entries"
    (And.intro @SvelteStdlib.FullInterp.interp_nullish
    (And.intro @SvelteStdlib.FullInterp.interp_arr
    @SvelteStdlib.FullInterp.interp_obj))

/-- **lib.motion.legacy.spring.set-options** (sec-legacy-spring): `set` MUST ignore the options `instant` and
    `preserveMomentum`: with a value that is not `undefined` or `null`, and `stiffness` or `damping` below 1,
    a `set` with only those options MUST NOT change the value synchronously. -/
def lib_motion_legacy_spring_set_options : Req := .of "lib.motion.legacy.spring.set-options"
    @SvelteStdlib.Pkg21StdlibMotion11.spring_set_options

/-- **lib.motion.legacy.spring.store** (sec-legacy-spring): `spring(value)` MUST return an object with the methods
    `subscribe`, `set` and `update` whose `subscribe` calls the subscriber synchronously with the current
    value and again whenever the value changes. -/
def lib_motion_legacy_spring_store : Req := .of "lib.motion.legacy.spring.store"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion11.spring_store
    (And.intro @SvelteStdlib.Pkg21StdlibMotion11.step_fed
    (And.intro @SvelteStdlib.Pkg21StdlibMotion11.not_safeNotEqual
    (And.intro @SvelteStdlib.Pkg21StdlibMotion11.write_spec
    (And.intro @SvelteStdlib.Pkg21StdlibMotion11.subscribe_spec
    @SvelteStdlib.Pkg21StdlibMotion11.unsubscribe_spec)))))

/-- **lib.motion.legacy.spring.params** (sec-legacy-spring): The returned object MUST have the properties
    `stiffness`, `damping` and `precision` (by default `0.15`, `0.8`, `0.01`), not clamped, and changes to
    them MUST apply from the next frame. -/
def lib_motion_legacy_spring_params : Req := .of "lib.motion.legacy.spring.params"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion11.spring_params
    @SvelteStdlib.Pkg21StdlibMotion11.get_run)

/-- **lib.motion.legacy.spring.step** (sec-legacy-spring): In each frame while the store is moving, its value MUST
    become the result of SpringStep, as for a `Spring` (lib.motion.spring.step). -/
def lib_motion_legacy_spring_step : Req := .of "lib.motion.legacy.spring.step"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion11.spring_step
    (And.intro @SvelteStdlib.Pkg21StdlibMotion11.frame_is
    (And.intro @SvelteStdlib.Pkg21StdlibMotion11.history_run
    (And.intro @SvelteStdlib.Pkg21StdlibMotion11.spring_like_class
    @SvelteStdlib.Pkg21StdlibMotion11.spring_step_plain))))

/-- **lib.motion.legacy.spring.immediate** (sec-legacy-spring): `set` MUST set the value synchronously and return
    a resolved promise when the value is `undefined` or `null`, when the option `hard` is truthy, or when both
    `stiffness` and `damping` are at least 1. -/
def lib_motion_legacy_spring_immediate : Req := .of "lib.motion.legacy.spring.immediate"
    @SvelteStdlib.Pkg21StdlibMotion11.spring_immediate

/-- **lib.motion.legacy.spring.soft** (sec-legacy-spring): When `set` is called with a truthy `soft` option and
    does not set the value synchronously (lib.motion.legacy.spring.immediate), the inverse mass MUST become 0
    and recover by `1 / (rate * 60)` per frame, where rate is `0.5` for ... -/
def lib_motion_legacy_spring_soft : Req := .of "lib.motion.legacy.spring.soft"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion11.spring_soft
    (And.intro @SvelteStdlib.Pkg21StdlibMotion11.im_run
    (And.intro @SvelteStdlib.Pkg21StdlibMotion07.recover_spec
    @SvelteStdlib.Pkg21StdlibMotion11.spring_soft_immediate)))

/-- **lib.motion.legacy.spring.update** (sec-legacy-spring): `update(fn)` MUST call `fn` with the target value and
    the current value and set the result as by `set`. -/
def lib_motion_legacy_spring_update : Req := .of "lib.motion.legacy.spring.update"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion11.spring_update
    @SvelteStdlib.Pkg21StdlibMotion11.spring_update_new)

/-- **lib.motion.legacy.spring.promise** (sec-legacy-spring): The promise returned by `set` MUST be resolved after
    the frame in which the store settles if no other `set` was called in the meantime; otherwise it MUST never
    be settled. -/
def lib_motion_legacy_spring_promise : Req := .of "lib.motion.legacy.spring.promise"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion11.spring_promise
    (And.intro @SvelteStdlib.Pkg21StdlibMotion11.stops_by_settling
    @SvelteStdlib.Pkg21StdlibMotion11.stale_run))

/-- **lib.motion.legacy.tweened.store** (sec-legacy-tweened): `tweened(value)` MUST return an object with the
    methods `subscribe`, `set` and `update` whose `subscribe` calls the subscriber synchronously with the
    current value and again whenever the value changes. -/
def lib_motion_legacy_tweened_store : Req := .of "lib.motion.legacy.tweened.store"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion11Tweened.tweened_store
    (And.intro @SvelteStdlib.Pkg21StdlibMotion11Tweened.step_wrote
    @SvelteStdlib.Pkg21StdlibMotion11Tweened.not_safeNotEqual))

/-- **lib.motion.legacy.tweened.frames** (sec-legacy-tweened): In each frame of a movement, the value MUST be
    computed as for a `Tween` (lib.motion.tween.frames, lib.motion.tween.end), with the options passed to
    `set` taking precedence over the defaults passed to `tweened`. -/
def lib_motion_legacy_tweened_frames : Req := .of "lib.motion.legacy.tweened.frames"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion11Tweened.tweened_frames
    (And.intro @SvelteStdlib.Pkg21StdlibMotion11Tweened.tweened_options
    (And.intro @SvelteStdlib.Pkg21StdlibMotion11Tweened.callback_tween
    (And.intro @SvelteStdlib.Pkg21StdlibMotion11Tweened.set_tween
    (And.intro @SvelteStdlib.Pkg21StdlibMotion11Tweened.step_tween
    (And.intro @SvelteStdlib.Pkg21StdlibMotion11Tweened.tweened_continues
    @SvelteStdlib.Pkg21StdlibMotion11Tweened.tweened_numbers))))))

/-- **lib.motion.legacy.tweened.immediate** (sec-legacy-tweened): `set` MUST set the value synchronously and
    return a resolved promise when the value is `undefined` or `null`, or when the duration is 0; with a
    duration of 0 and a value that is neither `undefined` nor `null`, it MUST also stop ... -/
def lib_motion_legacy_tweened_immediate : Req := .of "lib.motion.legacy.tweened.immediate"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion11Tweened.tweened_immediate
    (And.intro @SvelteStdlib.Pkg21StdlibMotion11Tweened.set_nullish
    @SvelteStdlib.Pkg21StdlibMotion11Tweened.idle_run))

/-- **lib.motion.legacy.tweened.update** (sec-legacy-tweened): `update(fn)` MUST call `fn` with the target value
    and the current value and set the result as by `set`. -/
def lib_motion_legacy_tweened_update : Req := .of "lib.motion.legacy.tweened.update"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion11Tweened.tweened_update
    @SvelteStdlib.Pkg21StdlibMotion11Tweened.tweened_update_new)

/-- **lib.motion.legacy.tweened.promise** (sec-legacy-tweened): The promise returned by `set` MUST be resolved
    after the last frame of the movement; the promise of a movement that is stopped by a later movement MUST
    never be settled. When a movement starts, every movement started by an ... -/
def lib_motion_legacy_tweened_promise : Req := .of "lib.motion.legacy.tweened.promise"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion11Tweened.tweened_promise
    (And.intro @SvelteStdlib.Pkg21StdlibMotion11Tweened.tweened_supersede
    (And.intro @SvelteStdlib.Pkg21StdlibMotion11Tweened.tweened_started_supersedes
    (And.intro @SvelteStdlib.Pkg21StdlibMotion11Tweened.tweened_continues
    (And.intro @SvelteStdlib.Pkg21StdlibMotion11Tweened.resolved_by_end
    @SvelteStdlib.Pkg21StdlibMotion11Tweened.stopped_run)))))

/-- **lib.motion.reduced.instance** (sec-prefers-reduced-motion): `prefersReducedMotion` MUST be an instance of
    the `MediaQuery` class exported by `svelte/reactivity`. -/
def lib_motion_reduced_instance : Req := .of "lib.motion.reduced.instance"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion02.reduced_instance
    (And.intro @SvelteStdlib.Pkg21StdlibMotion02.reduced_object
    (And.intro @SvelteStdlib.Pkg21StdlibMotion02.init_client
    @SvelteStdlib.Pkg21StdlibMotion02.init_server)))

/-- **lib.motion.reduced.current** (sec-prefers-reduced-motion): On the client, `prefersReducedMotion.current`
    MUST be the `matches` value of the `MediaQueryList` returned by
    `window.matchMedia("(prefers-reduced-motion: reduce)")`. -/
def lib_motion_reduced_current : Req := .of "lib.motion.reduced.current"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion02.reduced_current
    (And.intro @SvelteStdlib.Pkg21StdlibMotion02.reduced_object
    (And.intro @SvelteStdlib.Pkg21StdlibMotion02.after_obj
    @SvelteStdlib.Pkg21StdlibMotion02.normalize_reduce)))

/-- **lib.motion.reduced.reactive** (sec-prefers-reduced-motion): On the client, reading
    `prefersReducedMotion.current` in a reaction MUST make the reaction re-run when that `MediaQueryList`
    dispatches a `change` event, with the exception of lib.reactivity.mediaquery.reactive for a derived that
    ... -/
def lib_motion_reduced_reactive : Req := .of "lib.motion.reduced.reactive"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion15.reduced_reruns_effect
    (And.intro @SvelteStdlib.Pkg21StdlibMotion15.reduced_reruns_derived
    (And.intro @SvelteStdlib.Pkg21StdlibMotion15.reduced_reread_derived
    (And.intro @SvelteStdlib.Pkg21StdlibMotion15.reduced_read
    @SvelteStdlib.Pkg21StdlibMotion15.reduced_object))))

/-- **lib.motion.reduced.server** (sec-prefers-reduced-motion): During server rendering,
    `prefersReducedMotion.current` MUST be `false`. -/
def lib_motion_reduced_server : Req := .of "lib.motion.reduced.server"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion02.reduced_server
    (And.intro @SvelteStdlib.Pkg21StdlibMotion02.reduced_object
    @SvelteStdlib.Pkg21StdlibMotion02.init_server))

/-- **lib.transition.exports** (sec-svelte-transition): The module `svelte/transition` MUST export the functions
    `fade`, `blur`, `fly`, `slide`, `scale`, `draw` and `crossfade`. -/
def lib_transition_exports : Req := .of "lib.transition.exports"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion02.transition_exports
    @SvelteStdlib.Pkg21StdlibMotion02.depth_suffices)

/-- **lib.transition.params-default** (sec-transition-common): When the parameters argument is `undefined` or
    omitted, or a parameter's value is `undefined`, the transition functions of this module MUST use the
    default value of that parameter. -/
def lib_transition_params_default : Req := .of "lib.transition.params-default"
    (And.intro @SvelteRender.Pkg21StdlibMotion03.params_default
    (And.intro @SvelteRender.Pkg21StdlibMotion03.params_default_crossfade
    (And.intro @SvelteRender.Pkg21StdlibMotion03.bind_eff
    @SvelteRender.Pkg21StdlibMotion03.crossfade_returns)))

/-- **lib.transition.config-shape** (sec-transition-common): The configuration returned by `fade`, `blur`, `fly`,
    `slide`, `scale` and `draw` MUST have the properties `delay`, `duration`, `easing` and `css` and MUST NOT
    have a `tick` property. -/
def lib_transition_config_shape : Req := .of "lib.transition.config-shape"
    @SvelteRender.Pkg21StdlibMotion03.config_shape

/-- **lib.transition.computed-at-call** (sec-transition-common): The computed styles of the target MUST be read
    when the transition function is called: changing the target's styles afterwards does not change the
    strings returned by `css`. -/
def lib_transition_computed_at_call : Req := .of "lib.transition.computed-at-call"
    (And.intro @SvelteRender.Pkg21StdlibMotion03.computed_at_call
    (And.intro @SvelteRender.Pkg21StdlibMotion03.computed_at_call_crossfade
    (And.intro @SvelteRender.Pkg21StdlibMotion03.crossfade_returns
    @SvelteRender.Pkg21StdlibMotion03.config_shape)))

/-- **lib.transition.fade.config** (sec-transition-fade): `fade` MUST return a configuration with the parameters
    `delay`, `duration` and `easing`, with defaults `0`, `400` and the identity function. -/
def lib_transition_fade_config : Req := .of "lib.transition.fade.config"
    (And.intro @SvelteRender.Pkg21StdlibMotion03.fade_config
    @SvelteRender.Pkg21StdlibMotion03.params_default)

/-- **lib.transition.fade.css** (sec-transition-fade): The `css` function of `fade` MUST return the declaration
    `opacity: ` followed by `t * o`, where *o* is the computed opacity of the target. -/
def lib_transition_fade_css : Req := .of "lib.transition.fade.css"
    (And.intro @SvelteRender.Pkg21StdlibMotion03.fade_css
    @SvelteRender.Pkg21StdlibMotion03.spells_text)

/-- **lib.transition.directive** (sec-transition-directive-use): When a function of this module is used by a
    transition directive, the transition MUST run as specified by sec-transition-run with the configuration
    that the function returns: for example, an intro with `transition:fade` sets the ... -/
def lib_transition_directive : Req := .of "lib.transition.directive"
    (And.intro @SvelteRender.Pkg21StdlibMotion06.transition_directive
    (And.intro @SvelteRender.Pkg21StdlibMotion06.run_origin
    (And.intro @SvelteRender.Pkg21StdlibMotion06.directive_requested
    (And.intro @SvelteRender.Pkg21StdlibMotion06.directive_called
    (And.intro @SvelteRender.Pkg21StdlibMotion06.directive_kept
    (And.intro @SvelteRender.Pkg21StdlibMotion06.frame_lives
    (And.intro @SvelteRender.Pkg21StdlibMotion06.flush_lives
    (And.intro @SvelteRender.Pkg21StdlibMotion06.reversed_start
    (And.intro @SvelteRender.Pkg21StdlibMotion06.run_follows
    (And.intro @SvelteRender.Pkg21StdlibMotion06.lib_css
    (And.intro @SvelteRender.Pkg21StdlibMotion06.fade_opacity
    (And.intro @SvelteRender.Pkg21StdlibMotion06.fade_element
    (And.intro @SvelteRender.Pkg21StdlibMotion06.parse_spells
    @SvelteRender.Pkg21StdlibMotion06.reach_rest)))))))))))))

/-- **lib.transition.css-unit** (sec-splitcssunit): A length parameter of `fly` (`x`, `y`) or `blur` (`amount`)
    that is a Number MUST be used in pixels; a String consisting of a number followed by a unit (optionally
    surrounded by white space) MUST be used with that unit, and a ... -/
def lib_transition_css_unit : Req := .of "lib.transition.css-unit"
    (And.intro @SvelteRender.Pkg21StdlibMotion03.css_unit
    (And.intro @SvelteRender.Pkg21StdlibMotion03.Length.eff
    (And.intro @SvelteRender.Pkg21StdlibMotion03.split_unit
    (And.intro @SvelteRender.Pkg21StdlibMotion03.match_unit
    @SvelteRender.Pkg21StdlibMotion03.parseFloat_numeral))))

/-- **lib.transition.blur.config** (sec-transition-blur): `blur` MUST return a configuration with the parameters
    `delay`, `duration` and `easing`, with defaults `0`, `400` and an easing function equal to `cubicInOut`. -/
def lib_transition_blur_config : Req := .of "lib.transition.blur.config"
    (And.intro @SvelteRender.Pkg21StdlibMotion03.blur_config
    @SvelteRender.Pkg21StdlibMotion03.params_default)

/-- **lib.transition.blur.css** (sec-transition-blur): The `css` function of `blur` MUST return the declarations
    given above, with `amount` defaulting to `5` and `opacity` to `0`. -/
def lib_transition_blur_css : Req := .of "lib.transition.blur.css"
    (And.intro @SvelteRender.Pkg21StdlibMotion03.blur_css
    @SvelteRender.Pkg21StdlibMotion03.spells_text)

/-- **lib.transition.fly.config** (sec-transition-fly): `fly` MUST return a configuration with the parameters
    `delay`, `duration` and `easing`, with defaults `0`, `400` and an easing function equal to `cubicOut`. -/
def lib_transition_fly_config : Req := .of "lib.transition.fly.config"
    (And.intro @SvelteRender.Pkg21StdlibMotion03.fly_config
    @SvelteRender.Pkg21StdlibMotion03.params_default)

/-- **lib.transition.fly.css** (sec-transition-fly): The `css` function of `fly` MUST return the declarations
    given above, keeping the base transform of the target before the translation. -/
def lib_transition_fly_css : Req := .of "lib.transition.fly.css"
    (And.intro @SvelteRender.Pkg21StdlibMotion03.fly_css
    @SvelteRender.Pkg21StdlibMotion03.spells_text)

/-- **lib.transition.slide.config** (sec-transition-slide): `slide` MUST return a configuration with the
    parameters `delay`, `duration` and `easing`, with defaults `0`, `400` and an easing function equal to
    `cubicOut`. -/
def lib_transition_slide_config : Req := .of "lib.transition.slide.config"
    @SvelteRender.Pkg21StdlibMotion04.slide_config

/-- **lib.transition.slide.css** (sec-transition-slide): The `css` function of `slide` with `axis` `"y"` (or
    omitted) MUST return the declarations given above for `height`, `padding-top`, `padding-bottom`,
    `margin-top`, `margin-bottom`, `border-top-width`, `border-bottom-width` and ... -/
def lib_transition_slide_css : Req := .of "lib.transition.slide.css"
    (And.intro @SvelteRender.Pkg21StdlibMotion04.slide_css
    @SvelteRender.Pkg21StdlibMotion03.spells_text)

/-- **lib.transition.slide.axis-x** (sec-transition-slide): With any `axis` other than `"y"`, the `css` function
    of `slide` MUST use `width`, `left`, `right` and `min-width` instead. -/
def lib_transition_slide_axis_x : Req := .of "lib.transition.slide.axis-x"
    (And.intro @SvelteRender.Pkg21StdlibMotion04.slide_axis_x
    @SvelteRender.Pkg21StdlibMotion03.spells_text)

/-- **lib.transition.slide.unresolved** (sec-transition-slide): A dimension whose computed value does not start
    with a number (for example `auto`) MUST be omitted from the declarations. -/
def lib_transition_slide_unresolved : Req := .of "lib.transition.slide.unresolved"
    (And.intro @SvelteRender.Pkg21StdlibMotion04.slide_unresolved
    @SvelteRender.Pkg21StdlibMotion04.parseFloat_nan)

/-- **lib.transition.slide.warning** (sec-transition-slide-warning): In development mode
    (sec-term-development-mode), when `slide` is called for a node whose computed `display` contains
    `contents`, `inline` or `table` (as a substring), the runtime MUST emit the runtime warning ... -/
def lib_transition_slide_warning : Req := .of "lib.transition.slide.warning"
    (And.intro @SvelteRender.Pkg21StdlibMotion04.slide_warning
    (And.intro @SvelteRender.Pkg21StdlibMotion04.emits_iff
    (And.intro @SvelteRender.Pkg21StdlibMotion04.search_warns
    @SvelteRender.Pkg21StdlibMotion04.transitionD_result)))

/-- **lib.transition.slide.warning-once** (sec-transition-slide-warning): After emitting
    `transition_slide_display`, the runtime MUST NOT emit it again for calls of `slide` made before a
    microtask that the call that emitted it has queued runs; it MUST emit it again for a call made after that.
    A call ... -/
def lib_transition_slide_warning_once : Req := .of "lib.transition.slide.warning-once"
    (And.intro @SvelteRender.Pkg21StdlibMotion04.warning_once
    (And.intro @SvelteRender.Pkg21StdlibMotion04.flag_reason
    @SvelteRender.Pkg21StdlibMotion04.warning_microtask))

/-- **lib.transition.scale.config** (sec-transition-scale): `scale` MUST return a configuration with the
    parameters `delay`, `duration` and `easing`, with defaults `0`, `400` and an easing function equal to
    `cubicOut`. -/
def lib_transition_scale_config : Req := .of "lib.transition.scale.config"
    (And.intro @SvelteRender.Pkg21StdlibMotion03.scale_config
    @SvelteRender.Pkg21StdlibMotion03.params_default)

/-- **lib.transition.scale.css** (sec-transition-scale): The `css` function of `scale` MUST return the
    declarations given above. -/
def lib_transition_scale_css : Req := .of "lib.transition.scale.css"
    (And.intro @SvelteRender.Pkg21StdlibMotion03.scale_css
    @SvelteRender.Pkg21StdlibMotion03.spells_text)

/-- **lib.transition.draw.config** (sec-transition-draw): `draw` MUST return a configuration with `delay` (default
    `0`) and `easing` (default equal to `cubicInOut`) and the duration given above. -/
def lib_transition_draw_config : Req := .of "lib.transition.draw.config"
    (And.intro @SvelteRender.Pkg21StdlibMotion04.draw_config
    @SvelteRender.Pkg21StdlibMotion04.draw_duration)

/-- **lib.transition.draw.length** (sec-transition-draw): The length used by `draw` MUST be the result of the
    node's `getTotalLength()`, plus the integer part of its computed stroke width when its computed
    `stroke-linecap` is not `butt`. -/
def lib_transition_draw_length : Req := .of "lib.transition.draw.length"
    (And.intro @SvelteRender.Pkg21StdlibMotion04.draw_length
    (And.intro @SvelteRender.Pkg21StdlibMotion04.integer_part
    (And.intro @SvelteRender.Pkg21StdlibMotion04.draw_css
    @SvelteRender.Pkg21StdlibMotion04.draw_duration)))

/-- **lib.transition.draw.duration** (sec-transition-draw): The duration of a `draw` configuration MUST be `800`
    when neither `duration` nor `speed` is given, `len / speed` when only `speed` is given, and
    `duration(len)` when `duration` is a function; a `duration` that is not `undefined` ... -/
def lib_transition_draw_duration : Req := .of "lib.transition.draw.duration"
    @SvelteRender.Pkg21StdlibMotion04.draw_duration

/-- **lib.transition.draw.css** (sec-transition-draw): The `css` function of `draw` MUST return the declarations
    given above. -/
def lib_transition_draw_css : Req := .of "lib.transition.draw.css"
    (And.intro @SvelteRender.Pkg21StdlibMotion04.draw_css
    @SvelteRender.Pkg21StdlibMotion03.spells_text)

/-- **lib.transition.crossfade.pair** (sec-crossfadeconfiguration): `crossfade` MUST return an Array of two
    functions, `send` and `receive`, each of which, when called with a node and a parameters object with a
    `key` property, records the node under that key and returns a deferred configuration ... -/
def lib_transition_crossfade_pair : Req := .of "lib.transition.crossfade.pair"
    (And.intro @SvelteRender.Pkg21StdlibMotion05.crossfade_pair
    (And.intro @SvelteRender.Pkg21StdlibMotion05.normKey_num
    @SvelteRender.Pkg21StdlibMotion05.normKey_other))

/-- **lib.transition.crossfade.counterpart** (sec-crossfadeconfiguration): When the deferred configuration of a
    node recorded by `send` (or `receive`) is called and a node is recorded under the same key by the other
    function, that entry MUST be removed, and the result MUST be CrossfadeConfiguration of ... -/
def lib_transition_crossfade_counterpart : Req := .of "lib.transition.crossfade.counterpart"
    (And.intro @SvelteRender.Pkg21StdlibMotion05.crossfade_counterpart
    (And.intro @SvelteRender.Pkg21StdlibMotion05.crossfade_flush
    @SvelteRender.Pkg21StdlibMotion05.crossfade_key_now))

/-- **lib.transition.crossfade.css** (sec-crossfadeconfiguration): The configuration produced for a counterpart
    MUST have the `delay`, `easing` and `duration` given by CrossfadeConfiguration (by default `0`, an easing
    function equal to `cubicOut`, and `Math.sqrt(d) * 30`), and a `css` function ... -/
def lib_transition_crossfade_css : Req := .of "lib.transition.crossfade.css"
    (And.intro @SvelteRender.Pkg21StdlibMotion05.crossfade_css
    @SvelteRender.Pkg21StdlibMotion03.spells_text)

/-- **lib.transition.crossfade.params** (sec-crossfadeconfiguration): Parameters given to `send` or `receive` MUST
    take precedence over the parameters given to `crossfade`; a `duration` function MUST be called with the
    distance `d`. The parameters given to `crossfade` MUST be its argument's own ... -/
def lib_transition_crossfade_params : Req := .of "lib.transition.crossfade.params"
    (And.intro @SvelteRender.Pkg21StdlibMotion05.crossfade_params
    (And.intro @SvelteRender.Pkg21StdlibMotion05.crossfade_merge
    (And.intro @SvelteRender.Pkg21StdlibMotion05.crossfade_css
    @SvelteRender.Pkg21StdlibMotion05.crossfade_events)))

/-- **lib.transition.crossfade.fallback** (sec-crossfadeconfiguration): When no node is recorded under the key by
    the other function, the deferred configuration MUST remove the node's own entry and return the result of
    calling `fallback` with the node, the parameters given to `send` or `receive` (not ... -/
def lib_transition_crossfade_fallback : Req := .of "lib.transition.crossfade.fallback"
    (And.intro @SvelteRender.Pkg21StdlibMotion05.crossfade_fallback
    @SvelteRender.Pkg21StdlibMotion05.crossfade_key_now)

/-- **lib.transition.crossfade.no-fallback** (sec-crossfadeconfiguration): When there is no counterpart and
    `fallback` is not given, the deferred configuration MUST return `undefined` (so the transition has no
    duration and no CSS, transition.config.defaults); when `fallback` is given but is falsy (for ... -/
def lib_transition_crossfade_no_fallback : Req := .of "lib.transition.crossfade.no-fallback"
    (And.intro @SvelteRender.Pkg21StdlibMotion05.crossfade_no_fallback
    @SvelteRender.Pkg21StdlibMotion05.no_fallback_falsy)

/-- **lib.transition.crossfade.directive** (sec-transition-directive-use): When, in one flush, `send` is called as
    the `out:` transition of exactly one element that is removed, with a key, and `receive` of the same
    `crossfade` call as the `in:` transition of exactly one element that is inserted, with ... -/
def lib_transition_crossfade_directive : Req := .of "lib.transition.crossfade.directive"
    (And.intro @SvelteRender.Pkg21StdlibMotion06.crossfade_pair
    (And.intro @SvelteRender.Pkg21StdlibMotion06.crossfade_alone
    (And.intro @SvelteRender.Pkg21StdlibMotion06.crossfade_fresh
    (And.intro @SvelteRender.Pkg21StdlibMotion06.directive_requested
    (And.intro @SvelteRender.Pkg21StdlibMotion06.directive_kept
    (And.intro @SvelteRender.Pkg21StdlibMotion06.tasks_clear
    (And.intro @SvelteRender.Pkg21StdlibMotion06.run_follows
    (And.intro @SvelteRender.Pkg21StdlibMotion06.reach_rest
    @SvelteRender.Pkg21StdlibMotion05.crossfade_css))))))))

/-- **lib.animate.exports** (sec-svelte-animate): The module `svelte/animate` MUST export the function `flip`. -/
def lib_animate_exports : Req := .of "lib.animate.exports"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion02.animate_exports
    @SvelteStdlib.Pkg21StdlibMotion02.depth_suffices)

/-- **lib.animate.flip.config** (sec-effectivezoom): `flip` MUST return a configuration with exactly the
    properties `delay`, `duration`, `easing` and `css` (no `tick`), with `delay` defaulting to `0` and
    `easing` to a function equal to `cubicOut`. -/
def lib_animate_flip_config : Req := .of "lib.animate.flip.config"
    @SvelteRender.Pkg21StdlibMotion05.flip_config

/-- **lib.animate.flip.translate** (sec-effectivezoom): The translation of the `css` function of `flip` at *u* = 1
    MUST be the offset (dx, dy) of steps 3 to 9: the distance between the positions of the transform origin in
    the `from` and `to` rectangles, scaled by the ratio of the ... -/
def lib_animate_flip_translate : Req := .of "lib.animate.flip.translate"
    (And.intro @SvelteRender.Pkg21StdlibMotion05.flip_translate
    (And.intro @SvelteRender.Pkg21StdlibMotion05.offset_meaning
    @SvelteRender.Pkg21StdlibMotion05.flip_box))

/-- **lib.animate.flip.scale** (sec-effectivezoom): The scale of the `css` function of `flip` MUST be `t + u *
    (from.width / to.width)` horizontally and `t + u * (from.height / to.height)` vertically. -/
def lib_animate_flip_scale : Req := .of "lib.animate.flip.scale"
    (And.intro @SvelteRender.Pkg21StdlibMotion05.flip_scale
    @SvelteRender.Pkg21StdlibMotion05.flip_box)

/-- **lib.animate.flip.zoom** (sec-effectivezoom): The translation MUST be divided by the effective zoom of the
    element (EffectiveZoom). -/
def lib_animate_flip_zoom : Req := .of "lib.animate.flip.zoom"
    (And.intro @SvelteRender.Pkg21StdlibMotion05.flip_zoom
    (And.intro @SvelteRender.Pkg21StdlibMotion05.getZoom_spec
    (And.intro @SvelteRender.Pkg21StdlibMotion05.ancestors_exist
    @SvelteRender.Pkg21StdlibMotion05.offset_zoom)))

/-- **lib.animate.flip.duration** (sec-effectivezoom): When `duration` is a function (by default `d =>
    Math.sqrt(d) * 120`), it MUST be called with the length of the translation, `Math.sqrt(dx * dx + dy *
    dy)`, and its result used as the duration; otherwise `duration` MUST be used as ... -/
def lib_animate_flip_duration : Req := .of "lib.animate.flip.duration"
    @SvelteRender.Pkg21StdlibMotion05.flip_duration

/-- **lib.animate.flip.css** (sec-effectivezoom): The `css` function of `flip` MUST return a single `transform`
    declaration that keeps the element's base transform before the translation and the scale. -/
def lib_animate_flip_css : Req := .of "lib.animate.flip.css"
    (And.intro @SvelteRender.Pkg21StdlibMotion05.flip_css
    @SvelteRender.Pkg21StdlibMotion03.spells_text)

/-- **lib.animate.flip.directive** (sec-animate-directive-use): When `flip` is used by an `animate:` directive of
    a keyed each block, the animation MUST run as specified by sec-animate-directive with the configuration
    that `flip` returns for the item's element and its `from` and `to` ... -/
def lib_animate_flip_directive : Req := .of "lib.animate.flip.directive"
    (And.intro @SvelteRender.Pkg21StdlibMotion06.flip_directive
    (And.intro @SvelteRender.Pkg21StdlibMotion06.flip_styles
    (And.intro @SvelteRender.Pkg21StdlibMotion06.flip_lives
    (And.intro @SvelteRender.Pkg21StdlibMotion06.style_of_last
    (And.intro @SvelteRender.Pkg21StdlibMotion06.flush_order
    (And.intro @SvelteRender.Pkg21StdlibMotion06.run_follows
    (And.intro @SvelteRender.Pkg21StdlibMotion06.reach_rest
    @SvelteRender.Pkg21StdlibMotion05.flip_css)))))))

/-- **lib.easing.exports** (sec-svelte-easing): The module `svelte/easing` MUST export exactly the following 31
    functions: `linear`, `backIn`, `backOut`, `backInOut`, `bounceIn`, `bounceOut`, `bounceInOut`, `circIn`,
    `circOut`, `circInOut`, `cubicIn`, `cubicOut`, `cubicInOut`, ... -/
def lib_easing_exports : Req := .of "lib.easing.exports"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion02.easing_exports
    @SvelteStdlib.Pkg21StdlibMotion02.depth_suffices)

/-- **lib.easing.linear** (sec-easing-linear): `linear(t)` MUST return *t*. -/
def lib_easing_linear : Req := .of "lib.easing.linear"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion01.linear_req
    @SvelteStdlib.Pkg21StdlibMotion01.exact_linear)

/-- **lib.easing.back** (sec-easing-back-elastic-bounce): `backIn`, `backOut` and `backInOut` MUST return the
    values given in the table above. -/
def lib_easing_back : Req := .of "lib.easing.back"
    @SvelteStdlib.Pkg21StdlibMotion01.back_req

/-- **lib.easing.bounce** (sec-easing-back-elastic-bounce): `bounceOut`, `bounceIn` and `bounceInOut` MUST return
    the values given in the tables above. -/
def lib_easing_bounce : Req := .of "lib.easing.bounce"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion01.bounce_req
    @SvelteStdlib.Pkg21StdlibMotion01.bounce_conforms)

/-- **lib.easing.circ** (sec-easing-sine-expo-circ): `circIn`, `circOut` and `circInOut` MUST return the values
    given in the table above. For arguments outside the interval from 0 to 1 the result is NaN where the
    argument of the square root, as computed in double precision ... -/
def lib_easing_circ : Req := .of "lib.easing.circ"
    @SvelteStdlib.Pkg21StdlibMotion01.circ_req

/-- **lib.easing.cubic** (sec-easing-polynomial): `cubicIn`, `cubicOut` and `cubicInOut` MUST return the values
    given in the table above. -/
def lib_easing_cubic : Req := .of "lib.easing.cubic"
    @SvelteStdlib.Pkg21StdlibMotion01.cubic_req

/-- **lib.easing.elastic** (sec-easing-back-elastic-bounce): `elasticIn`, `elasticOut` and `elasticInOut` MUST
    return the values given in the table above. -/
def lib_easing_elastic : Req := .of "lib.easing.elastic"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion01.elastic_req
    @SvelteStdlib.Pkg21StdlibMotion01.elastic_exact)

/-- **lib.easing.expo** (sec-easing-sine-expo-circ): `expoIn`, `expoOut` and `expoInOut` MUST return the values
    given in the table above. In particular `expoIn(0)` and `expoInOut(0)` MUST be exactly `0` and
    `expoOut(1)`, `expoInOut(1)` MUST be exactly `1`. -/
def lib_easing_expo : Req := .of "lib.easing.expo"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion01.expo_req
    @SvelteStdlib.Pkg21StdlibMotion01.expo_exact_values)

/-- **lib.easing.quad** (sec-easing-polynomial): `quadIn`, `quadOut` and `quadInOut` MUST return the values given
    in the table above. -/
def lib_easing_quad : Req := .of "lib.easing.quad"
    @SvelteStdlib.Pkg21StdlibMotion01.quad_req

/-- **lib.easing.quart** (sec-easing-polynomial): `quartIn`, `quartOut` and `quartInOut` MUST return the values
    given in the table above. -/
def lib_easing_quart : Req := .of "lib.easing.quart"
    @SvelteStdlib.Pkg21StdlibMotion01.quart_req

/-- **lib.easing.quint** (sec-easing-polynomial): `quintIn`, `quintOut` and `quintInOut` MUST return the values
    given in the table above. -/
def lib_easing_quint : Req := .of "lib.easing.quint"
    @SvelteStdlib.Pkg21StdlibMotion01.quint_req

/-- **lib.easing.sine** (sec-easing-sine-expo-circ): `sineIn`, `sineOut` and `sineInOut` MUST return the values
    given in the table above. In particular `sineIn(1)` MUST be exactly `1` and `sineIn(0)` exactly `0`. -/
def lib_easing_sine : Req := .of "lib.easing.sine"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion01.sine_req
    @SvelteStdlib.Pkg21StdlibMotion01.sine_exact)

/-- **lib.events.exports** (sec-svelte-events): The module `svelte/events` MUST export the function `on`. -/
def lib_events_exports : Req := .of "lib.events.exports"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion02.events_exports
    @SvelteStdlib.Pkg21StdlibMotion02.depth_suffices)

/-- **lib.events.on.listener** (sec-events-on): `on(target, type, handler)` MUST add a listener for events of type
    *type* to *target*, which may be any `EventTarget` (an element, `window`, `document`, a `MediaQueryList`,
    ...), and MUST call `handler` with the event as its only ... -/
def lib_events_on_listener : Req := .of "lib.events.on.listener"
    (And.intro @SvelteRender.Pkg21StdlibMotion13.on_adds
    (And.intro @SvelteRender.Pkg21StdlibMotion13.on_called_exact
    (And.intro @SvelteRender.Pkg21StdlibMotion13.on_called
    (And.intro @SvelteRender.Pkg21StdlibMotion13.on_called_other
    (And.intro @SvelteRender.Pkg21StdlibMotion13.on_call
    @SvelteRender.Pkg12Events05.on_reached)))))

/-- **lib.events.on.remove** (sec-events-on): The function returned by `on` MUST remove the listener when called;
    calling it more than once has no further effect. -/
def lib_events_on_remove : Req := .of "lib.events.on.remove"
    (And.intro @SvelteRender.Pkg21StdlibMotion13.on_remove
    (And.intro @SvelteRender.Pkg21StdlibMotion13.removed_during
    @SvelteRender.Pkg12Events05.removed_never))

/-- **lib.events.on.order** (sec-events-on): A bubble-phase listener added with `on` to an ancestor of the event
    target MUST be called after the delegated handlers (`onclick` and other delegated event attributes,
    sec-event-delegation) of the nodes between the target and ... -/
def lib_events_on_order : Req := .of "lib.events.on.order"
    (And.intro @SvelteRender.Pkg21StdlibMotion13.on_order
    (And.intro @SvelteRender.Pkg21StdlibMotion13.on_order_called
    (And.intro @SvelteRender.Pkg21StdlibMotion13.managed_before
    @SvelteRender.Pkg21StdlibMotion13.managed_after_inner)))

/-- **lib.events.on.stop** (sec-events-on): When a delegated handler of a descendant stops propagation, a
    bubble-phase listener added with `on` to an ancestor MUST NOT be called (event.delegate.stop-managed),
    unless propagation was already stopped when the delegated ... -/
def lib_events_on_stop : Req := .of "lib.events.on.stop"
    (And.intro @SvelteRender.Pkg21StdlibMotion13.on_stop
    (And.intro @SvelteRender.Pkg21StdlibMotion13.on_stop_only
    (And.intro @SvelteRender.Pkg21StdlibMotion13.on_stop_excepted
    (And.intro @SvelteRender.Pkg21StdlibMotion13.stop_ancestors
    @SvelteRender.Pkg21StdlibMotion13.stop_ancestors_only))))

/-- **lib.events.on.options** (sec-events-on): The options object MUST be passed to `addEventListener` and
    `removeEventListener`, so `once`, `passive` and `signal` have their DOM meaning. -/
def lib_events_on_options : Req := .of "lib.events.on.options"
    (And.intro @SvelteRender.Pkg21StdlibMotion13.on_call
    (And.intro @SvelteRender.Pkg21StdlibMotion13.on_remove
    (And.intro @SvelteRender.Pkg21StdlibMotion13.on_once
    (And.intro @SvelteRender.Pkg21StdlibMotion13.on_signal
    (And.intro @SvelteRender.Pkg21StdlibMotion13.on_signal_aborted
    @SvelteRender.Pkg21StdlibMotion13.on_passive)))))

/-- **lib.events.on.capture** (sec-events-on): When the `capture` option is true, the listener MUST be a capture
    listener and MUST be called before any delegated handler of the same dispatch. -/
def lib_events_on_capture : Req := .of "lib.events.on.capture"
    (And.intro @SvelteRender.BindEvents.capture_first
    @SvelteRender.Rows1112Thr.full_log_thr)

/-- **lib.events.on.untracked** (sec-events-on): The handler MUST be called with no active reaction and no active
    effect: signals that it reads do not become dependencies of a reaction, even when the event is dispatched
    synchronously while a reaction runs. -/
def lib_events_on_untracked : Req := .of "lib.events.on.untracked"
    (And.intro @SvelteRender.Pkg21StdlibMotion13.on_untracked
    (And.intro @SvelteRender.Pkg21StdlibMotion13.on_context
    (And.intro @SvelteRender.Pkg21StdlibMotion13.dispatch_reads
    @SvelteRender.Pkg21StdlibMotion13.effect_reads)))

/-- **lib.attachments.exports** (sec-svelte-attachments): The module `svelte/attachments` MUST export the
    functions `createAttachmentKey` and `fromAction`. -/
def lib_attachments_exports : Req := .of "lib.attachments.exports"
    (And.intro @SvelteStdlib.Pkg21StdlibMotion02.attachments_exports
    @SvelteStdlib.Pkg21StdlibMotion02.depth_suffices)

/-- **lib.attachments.key.symbol** (sec-createattachmentkey): `createAttachmentKey()` MUST return a Symbol, and
    each call MUST return a Symbol that is different from every Symbol returned before. -/
def lib_attachments_key_symbol : Req := .of "lib.attachments.key.symbol"
    (And.intro @SvelteRender.Pkg21StdlibMotion14.key_symbol
    @SvelteRender.Pkg21StdlibMotion14.key_symbols_differ)

/-- **lib.attachments.key.spread** (sec-createattachmentkey): A property whose key was returned by
    `createAttachmentKey()` and whose value is a function, in an object spread onto an element, MUST be
    applied as an attachment of the element (attach.key), and MUST NOT produce an attribute. -/
def lib_attachments_key_spread : Req := .of "lib.attachments.key.spread"
    (And.intro @SvelteRender.Pkg21StdlibMotion14.spread_key
    (And.intro @SvelteRender.Pkg21StdlibMotion14.spread_key_no_attribute
    (And.intro @SvelteRender.Pkg14ElementDirectives08.key_update_other
    @SvelteRender.Pkg14ElementDirectives08.key_update_falsy)))

/-- **lib.attachments.from-action.call** (sec-fromaction): When the attachment returned by `fromAction(action,
    fn)` is applied to an element, `action` MUST be called exactly once, with two arguments: the element and
    the value of `fn()` (or `undefined` when `fn` is not given). -/
def lib_attachments_from_action_call : Req := .of "lib.attachments.from-action.call"
    (And.intro @SvelteReactivity.Pkg21StdlibMotion14.from_action_call
    (And.intro @SvelteReactivity.Pkg21StdlibMotion14.flush_applied
    @SvelteReactivity.Pkg21StdlibMotion14.history))

/-- **lib.attachments.from-action.untracked** (sec-fromaction): The call of `action`, including the call of `fn`
    that produces its argument, MUST be untracked: a change of a signal read during that call does not apply
    the attachment again and does not call `action` again. -/
def lib_attachments_from_action_untracked : Req := .of "lib.attachments.from-action.untracked"
    (And.intro @SvelteReactivity.Pkg21StdlibMotion14.from_action_untracked
    (And.intro @SvelteReactivity.Pkg21StdlibMotion14.from_action_not_reapplied
    (And.intro @SvelteReactivity.Pkg21StdlibMotion14.from_action_one_call
    (And.intro @SvelteReactivity.Pkg21StdlibMotion14.from_action_stays
    @SvelteReactivity.Pkg21StdlibMotion14.Kept.no_call))))

/-- **lib.attachments.from-action.update** (sec-fromaction): If `action` returns an object with a truthy `update`
    property, then whenever a signal read by `fn` changes, `fn` MUST be called again and `update` MUST be
    called with its value as the only argument. `update` is not called when ... -/
def lib_attachments_from_action_update : Req := .of "lib.attachments.from-action.update"
    (And.intro @SvelteReactivity.Pkg21StdlibMotion14.from_action_update
    (And.intro @SvelteReactivity.Pkg21StdlibMotion14.from_action_update_settled
    (And.intro @SvelteReactivity.Pkg21StdlibMotion14.update_reads
    (And.intro @SvelteReactivity.Pkg21StdlibMotion14.update_registered
    (And.intro @SvelteReactivity.Pkg21StdlibMotion14.update_not_at_first
    @SvelteReactivity.Pkg21StdlibMotion14.update_current)))))

/-- **lib.attachments.from-action.update-after-blocks** (sec-fromaction): The effect of step 2.d.ii is an action
    update effect (sec-applyaction): when `update` is called because of a change, the DOM changes that blocks
    make for the same change MUST have been applied (use.update.after-blocks). -/
def lib_attachments_from_action_update_after_blocks : Req := .of "lib.attachments.from-action.update-after-blocks"
    @SvelteRender.ActionOrder.update_sees_blocks

/-- **lib.attachments.from-action.no-update** (sec-fromaction): If the result of `action` has no truthy `update`
    property, `fn` MUST NOT be called again after the action has been called. -/
def lib_attachments_from_action_no_update : Req := .of "lib.attachments.from-action.no-update"
    (And.intro @SvelteReactivity.Pkg21StdlibMotion14.from_action_no_update
    (And.intro @SvelteReactivity.Pkg21StdlibMotion14.no_update_life
    @SvelteReactivity.Pkg21StdlibMotion14.method_none))

/-- **lib.attachments.from-action.destroy** (sec-fromaction): If `action` returns an object with a truthy
    `destroy` property, `destroy` MUST be called once, with no arguments, when the attachment is cleaned up
    (when its element is removed, or when the attach tag's expression changes to ... -/
def lib_attachments_from_action_destroy : Req := .of "lib.attachments.from-action.destroy"
    (And.intro @SvelteReactivity.Pkg21StdlibMotion14.from_action_destroy
    (And.intro @SvelteReactivity.Pkg21StdlibMotion14.from_action_destroy_when
    (And.intro @SvelteReactivity.Pkg21StdlibMotion14.from_action_expr_runs
    (And.intro @SvelteReactivity.Pkg21StdlibMotion14.destroy_registered
    (And.intro @SvelteReactivity.Pkg21StdlibMotion14.from_action_destroy_settled
    (And.intro @SvelteReactivity.Pkg21StdlibMotion14.seen
    @SvelteReactivity.Pkg21StdlibMotion14.from_action_stays))))))

/-- **lib.attachments.from-action.not-method** (sec-fromaction): `update` and `destroy` MUST NOT be called as
    methods of the object returned by `action`: their this value is not that object. -/
def lib_attachments_from_action_not_method : Req := .of "lib.attachments.from-action.not-method"
    (And.intro @SvelteReactivity.Pkg21StdlibMotion14.from_action_not_method
    @SvelteReactivity.Pkg21StdlibMotion14.methods_of_result)

/-- **lib.attachments.from-action.result** (sec-fromaction): When `action` returns `undefined`, `null`, or an
    object without `update` and `destroy`, the attachment MUST be applied without error and nothing further
    happens. -/
def lib_attachments_from_action_result : Req := .of "lib.attachments.from-action.result"
    (And.intro @SvelteReactivity.Pkg21StdlibMotion14.from_action_result
    (And.intro @SvelteReactivity.Pkg21StdlibMotion14.from_action_result_nothing
    (And.intro @SvelteReactivity.Pkg21StdlibMotion14.method_none
    @SvelteReactivity.Pkg21StdlibMotion14.no_update_life)))

end SvelteElements.Pkg00Front18.Reqs
