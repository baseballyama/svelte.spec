---
id: sec-intros-outros
title: Intros and outros
---

This clause specifies which transitions play when content is added to or removed from the document, and how outros delay the removal of content.

## Transition scopes {#sec-transition-scopes}

Content is added and removed in units. A **removable unit** is the content instantiated for:

- a branch of an if block ([[ref:sec-if-block]]): the fragment of the `{#if}`, of an `{:else if}` or of the `{:else}` clause that is rendered;
- an item of an each block, or the `{:else}` fragment of an each block ([[ref:sec-each-block]]);
- a branch of an await block ([[ref:sec-await-block]]);
- the content of a key block ([[ref:sec-key-block]]);
- a render tag ([[ref:sec-render-tag]]), a dynamic component (`<svelte:component>`, or a component element whose constructor is not constant, [[ref:sec-components]]), and the element of a `<svelte:element>` ([[ref:sec-svelte-element]]), when the snippet, the component or the tag that they render changes.

The if, each, await and key blocks are **scoping blocks**. Render tags, dynamic components, `<svelte:element>`, `<svelte:boundary>`, component instances and the `{:else if}` clauses of an if block are not: an `{:else if}` clause belongs to the if block that contains it ([[ref:if.elseif.local-transitions]]).

The structure that these terms refer to is the tree of instantiated content, not the source text: the content of a component instance is enclosed by the place where the component is rendered, and the content of a snippet is enclosed by the render tag that renders it.

For an element *E* with a transition directive and a removable unit *U* that contains *E*, *E* is **directly in** *U* if no scoping block that is itself contained in *U* encloses *E*.

> EXAMPLE: In `{#if a}<p in:f></p>{#if b}<span in:f></span>{/if}{/if}`, the `p` element is directly in the branch of the outer if block, and the `span` element is directly in the branch of the inner if block but not directly in the branch of the outer one. An element of a child component rendered at the top level of the outer branch, or of a snippet rendered there, is directly in that branch.

## Intros {#sec-intros}

The agent state of the client runtime ([[ref:sec-reactivity-agent-state]]) has a Boolean field **IntrosEnabled**, which is true except while `mount` or `hydrate` instantiates a component with intros disabled ([[ref:transition.intro.mount-option]]) and while a `<svelte:element>` replaces its element ([[ref:transition.svelte-element.replace]]).

### MaybeScheduleIntro ( manager ) {#sec-maybescheduleintro}

```algorithm
MaybeScheduleIntro(manager)
1. If IntrosEnabled is false, return.
2. If manager.[[Global]] is false, then
   a. Let B be the innermost scoping block that encloses manager.[[Element]], or empty if there is none.
   b. If B is not empty and B is running for the first time (it is creating its initial content), return.
3. Create an effect in the current effect that, when it runs, performs TransitionIn(manager) with signal reads untracked ([[ref:sec-untrack]]).
4. Return.
```

The effect of step 3 runs during the flush that creates the element, after the element has been inserted into the document ([[ref:transition.fn.timing]]). If the element's content is destroyed before the effect runs, the intro does not play.

- [[req:transition.intro.global]] When an element with a global `transition:` or `in:` directive is created while IntrosEnabled is true, its intro MUST play, whatever caused the element to be created.
- [[req:transition.intro.local]] When an element with a local `transition:` or `in:` directive is created while IntrosEnabled is true, its intro MUST play if and only if the innermost scoping block enclosing it has already completed its first run, or there is no such block. Thus a local intro plays when its own block adds content because of a change of state (a branch selected, an item added, a key changed, a promise settled), and does not play when the content is created together with its block, for example because an enclosing block created it.
- [[req:transition.intro.local.transparent]] Content added by a render tag, a dynamic component or a `<svelte:element>` whose snippet, component or tag changes MUST play the local intros of the elements directly in it if the innermost scoping block enclosing it has already completed its first run, or there is no such block.

> NOTE: Whether the pending content of an await block is created by the block's first run is implementation-defined ([[ref:sec-await-block]], Annex E). In the reference it is created a microtask later, so its local intros play even when the await block is created together with an enclosing block.

### The intro option of mount and hydrate {#sec-transition-intro-option}

- [[req:transition.intro.mount-option]] `mount(component, options)` ([[ref:sec-mount]]) MUST set IntrosEnabled to the value of `options.intro` while it instantiates the component synchronously; IntrosEnabled is true again when `mount` returns. When `options.intro` is `undefined` it defaults to `true`. Intros of elements created while IntrosEnabled is false do not play, whether local or global.
- [[req:transition.intro.hydrate-option]] `hydrate(component, options)` MUST behave in the same way, except that `options.intro` defaults to `false`: by default no intro plays for content created by hydration.
- [[req:transition.intro.after-mount]] The intro option MUST only affect elements created while the component is instantiated by `mount` or `hydrate`. Content created later, by updates, plays its intros as specified above.
- [[req:transition.intro.async]] With the `experimental.async` compile option ([[ref:sec-async]]), the elements of the initial render of a component that `mount` instantiates, and the elements that `hydrate` adopts from the server-rendered HTML, MUST be subject to the intro option even when they are shown only after `mount` or `hydrate` has returned, because the component's script has a top-level `await`, its template contains `await` expressions, or a `<svelte:boundary>` shows its pending snippet until the promises settle: when the option is false, their intros do not play, and when it is true, they play as specified above.

Two cases are implementation-defined (Annex E): whether the intro option applies to a transition directive whose function reference or parameters expression refers to a binding declared after a top-level `await` of the script, and whether it applies to the content that `hydrate` creates for a `<svelte:boundary>` whose pending snippet the server rendered. The reference sets up the directive of the first case, and creates the content of the second case, only when the promises have settled, after `mount` or `hydrate` has returned, so their intros play whatever the option.

> NOTE: In the reference, the content of a block whose expression waits for a promise (`{#if await p}`, `{#key await p}`, `{#each await p as x}`, or a block whose expression depends on a top-level `await` of the script) is created when the promise has settled, after `mount` or `hydrate` has returned, so its global intros play although the option is false. This is a defect ([[ref:sec-annex-f-intro-async-block]]): the elements next to the block, whose component waits for the same promise, play none.

The value of IntrosEnabled for the rest of an instantiation with intros disabled, after a nested call of `mount` or `hydrate` made synchronously during it (for example from the top level of a component's script), is implementation-defined (Annex E). The reference sets IntrosEnabled to true when the nested call returns, instead of restoring false.

> NOTE: In the reference, a `<svelte:element>` ([[ref:sec-svelte-element]]) sets IntrosEnabled to true after each run of its block, including the first run during `mount` with `intro: false` and during `hydrate` with the default `intro`. Because the reference creates the transition managers of a template after all of the template's DOM, including the `<svelte:element>`, the intros of the elements of the component that contains the `<svelte:element>` then play, whether they come before or after it, as do the intros of content created later in the same instantiation. The intro of the `<svelte:element>` itself does not play. This specification treats that as a bug of the reference: [[ref:transition.intro.mount-option]] and [[ref:transition.intro.hydrate-option]] apply whatever the content contains. Evidence: the comment on `should_intro` in the reference (`render.js`, commits e8ce41815, sveltejs/svelte#10798, and ba93e5fce, sveltejs/svelte#12351) says that it is "false during hydration (unless `options.intro` is `true`)"; the documentation of `mount` (ba93e5fce) says that transitions play during the initial render "unless the `intro` option is set to `false`"; the assignment of true in `svelte-element.js` (e8ce41815, kept by b8627e511, sveltejs/svelte#16977) is meant to undo that block's own suppression of intros when its tag changes; and an ordinary element in place of the `<svelte:element>` gives no intro. The behavior is reported in sveltejs/svelte#15887, which is open; a maintainer asked there what the bug is, since global transitions play on `mount`, without addressing hydration or `intro: false`. It is unchanged after 5.59.2 (b3d8f3e68). The tests `13-transitions/intro-svelte-element-mount-false` and `13-transitions/intro-svelte-element-hydrate` are expected failures.

## Outros {#sec-outros}

When a construct removes a removable unit *U* because of a change of state, it does not remove *U*'s DOM nodes immediately. It performs PauseTransitions(*U*, *done*), where *done* destroys *U* ([[ref:sec-destroyeffect]]) and removes its DOM nodes. This is how PauseEffect ([[ref:sec-pauseeffect]]) handles transitions.

An each block ([[ref:sec-each-block]]) is the exception: the items that one update removes form an **outro group**. The each block performs PauseTransitions(*I*, *done*) for each item *I* of the group, where *done* only marks *I* as finished, and destroys all the items of the group, which removes their DOM nodes, when every item of the group is finished ([[ref:transition.outro.each-group]]).

When *done* is called after an outro finishes, outside a flush, *U* is destroyed with TeardownView ([[ref:sec-teardown-view]]) set to the teardown view of the flush that called PauseTransitions(*U*, *done*), with no derived values cached in it ([[ref:transition.outro.teardown-view]]).

### TransitionsOf ( U ) {#sec-transitionsof}

TransitionsOf(*U*) is the List of the transition managers *M* of the elements contained in *U* such that *M*.[[Global]] is true or *M*.[[Element]] is directly in *U*, excluding the managers of content that is already being removed (whose own removal has started earlier and has not been reverted).

### PauseTransitions ( U, done ) {#sec-pausetransitions}

```algorithm
PauseTransitions(U, done)
1. Let managers be TransitionsOf(U).
2. Let remaining be the number of elements of managers.
3. If remaining is 0, call done and return.
4. For each manager M of managers, in an implementation-defined order (Annex E), do
   a. Perform TransitionOut(M, a closure that performs the following steps):
      i. Set remaining to remaining - 1.
      ii. If remaining is 0, call done.
5. Return.
```

### ResumeTransitions ( U ) {#sec-resumetransitions}

When a construct selects a removable unit *U* again while it is being removed (for example an if block whose condition becomes truthy again during the outro of the branch, [[ref:if.update.resume-outro]]), the removal is cancelled: *done* is never called, and the construct performs ResumeTransitions(*U*).

```algorithm
ResumeTransitions(U)
1. For each manager M of TransitionsOf(U), do
   a. Perform TransitionIn(M).
2. Return.
```

ResumeEffect ([[ref:sec-resumeeffect]]) performs ResumeTransitions for the content of the resumed effect.

### TransitionIn ( manager ) {#sec-transitionin}

```algorithm
TransitionIn(manager)
1. Let element be manager.[[Element]].
2. Set element.inert to manager.[[InitialInert]].
3. If manager.[[Intro]] is false, then
   a. If manager.[[OutroRun]] is not empty, perform AbortRun(manager.[[OutroRun]]) ([[ref:sec-abortrun]]) and ResetRun(manager.[[OutroRun]]) ([[ref:sec-resetrun]]).
   b. Return.
4. If manager.[[Outro]] is false and manager.[[IntroRun]] is not empty, perform AbortRun(manager.[[IntroRun]]).
5. Let config be ? GetTransitionConfiguration(manager).
6. Set manager.[[IntroRun]] to RunTransition(element, config, manager.[[OutroRun]], 1, onBegin, onFinish), where
   a. onBegin dispatches the event introstart at element ([[ref:sec-transition-events]]);
   b. onFinish dispatches the event introend at element, then performs AbortRun(manager.[[IntroRun]]) (which removes the styles of the run), sets manager.[[IntroRun]] and manager.[[Config]] to empty, and restores any inline style that the implementation set on element to support the run.
7. Return.
```

When manager.[[Outro]] is false, manager.[[OutroRun]] is always empty, so a new intro of an `in:` directive always starts at progress 0.

### TransitionOut ( manager, done ) {#sec-transitionout}

```algorithm
TransitionOut(manager, done)
1. If manager.[[Outro]] is false, then
   a. Call done.
   b. Set manager.[[Config]] to empty.
   c. Return.
2. Set manager.[[Element]].inert to true.
3. Let config be ? GetTransitionConfiguration(manager).
4. Set manager.[[OutroRun]] to RunTransition(manager.[[Element]], config, manager.[[IntroRun]], 0, onBegin, onFinish), where
   a. onBegin dispatches the event outrostart at manager.[[Element]];
   b. onFinish dispatches the event outroend at manager.[[Element]] and then calls done.
5. Return.
```

### StopTransitions ( manager ) {#sec-stoptransitions}

When content is destroyed without PauseTransitions (because it is removed together with an enclosing unit whose removal does not wait for it, or because its component is unmounted), the implementation performs StopTransitions(*M*) for each transition manager *M* of the destroyed content:

```algorithm
StopTransitions(manager)
1. For each transition run r that TransitionIn or TransitionOut has created for manager, perform AbortRun(r) ([[ref:sec-abortrun]]).
2. Return unused.
```

These are not only manager.[[IntroRun]] and manager.[[OutroRun]], which are the latest runs. When a transition is reversed twice during its delay, both of these are waiting, and an earlier run still plays. AbortRun has no observable effect on a run that has already been aborted, or that has finished and whose styles have been removed.

### Requirements {#sec-outros-requirements}

- [[req:transition.outro.wait]] When a removable unit is removed and TransitionsOf the unit is not empty, all DOM nodes of the unit, including elements without transitions, MUST stay in the document until every outro started for it has finished, and MUST then be removed (for the items of an each block, when the other items of the same outro group can be removed too, [[ref:transition.outro.each-group]]).
- [[req:transition.outro.nested-change]] When a flush changes a block nested in a removable unit and then removes the unit, the DOM changes of the nested block MUST NOT be applied to the unit while its outros run: no content is created or removed in it and no transition of the nested block starts. If the unit is selected again, they are applied then.
- [[req:transition.outro.immediate]] When TransitionsOf a removed unit is empty, its DOM nodes MUST be removed during the flush that removes it.
- [[req:transition.outro.local]] A local outro MUST play when the removable unit that its element is directly in is removed, and MUST NOT play when its element is removed as part of an enclosing unit in which it is not directly in (its element is then removed together with that unit, without waiting for it).
- [[req:transition.outro.global]] A global outro MUST play when any removable unit containing its element is removed.
- [[req:transition.outro.inert]] While an outro of an element runs, the element's `inert` property MUST be true. When the element's content is selected again, its `inert` property MUST be restored to the value it had when the element was created.
- [[req:transition.outro.in-only]] An `in:` directive MUST NOT delay the removal of its element.
- [[req:transition.outro.resume]] When a removable unit is selected again while it is being removed, its DOM nodes MUST be kept, and TransitionIn MUST be performed for each manager of TransitionsOf the unit: bidirectional transitions reverse ([[ref:sec-transition-reversal]]), `out:` outros are aborted, and `in:` intros play from the start.

> NOTE: In the reference, the local intros of the elements in a nested block whose expression never changes (`{#if on}` with `let on = true`) also play when the enclosing unit is selected again. This is a defect ([[ref:sec-annex-f-resume-static-block]]): the elements are not directly in the unit, and their outros do not play when it is removed. The test `13-transitions/resume-local-nested-if-static` is an expected failure.

- [[req:transition.outro.each-group]] When an update of an each block removes several items and TransitionsOf at least one of them is not empty, no item of that outro group MUST be removed from the document before the outros of all items of the group have finished, including items whose outros finish during the update and items for which TransitionsOf is empty; the items of the group MUST then be removed together.
- [[req:transition.outro.each-group-resume]] When an item of an outro group is selected again while the group is being removed, it MUST leave the group; if no other item of the group still has an outro running, the other items of the group MUST be removed during the update that selects it.
- [[req:transition.outro.teardown-view]] When content is destroyed outside a flush because its outros have finished, its teardown functions (including those of `$effect` and `onDestroy`) MUST see each source written by the batch whose flush started the removal with the value that source had before that batch, and every other source with its current value; deriveds are evaluated through that view, ignoring values cached for it before the outros finished. The value seen by the teardown of an `$effect` for a source that the effect read in its last run and that another batch wrote after the removal started is implementation-defined (Annex E). When such content is destroyed during a flush, as the items of an outro group are that leave during the update that selects another item of the group again ([[ref:transition.outro.each-group-resume]]), its teardown functions see the values of [[ref:reactivity.effect.teardown-previous-values]] instead.

> NOTE: A source written by the batch that started the removal is seen with its value from before that batch even if it has been written again since. This differs from other teardowns that run outside a flush ([[ref:reactivity.effect.teardown-current-values-outside-flush]]), which see current values.
- [[req:transition.outro.resume-removed]] When a unit is selected again while it is being removed, content nested in it whose own removal started before the removal of the unit (and was not reverted) MUST NOT be selected again by that: its outros continue and it is removed when they finish, unless its own construct selects it again.
- [[req:transition.outro.nested-global-resume]] When a unit is selected again while it is being removed, the global transitions of elements in scoping blocks nested in it MUST also play their intros.
- [[req:transition.stop]] When content with running transitions is destroyed without waiting for them, the runs MUST be aborted: their styles are removed, and no further `tick` calls and transition events occur for them. This includes a run that a waiting run was to replace.

> NOTE: The reference implementation aborts only the two runs that the manager holds, so after two reversals during the delay the run that plays goes on: its styles stay, and `tick` is called until its end. This is a defect ([[ref:sec-annex-f-stop-waiting-reversal]]); the tests `13-transitions/stop-waiting-reversals` and `13-transitions/stop-waiting-reversals-several` are expected failures.

## Elements of svelte:element {#sec-transition-svelte-element}

A `<svelte:element>` may carry transition directives ([[ref:transition.syntax]]). Its element is a removable unit whose content includes the element itself:

- [[req:transition.svelte-element.replace]] When the tag of a `<svelte:element>` changes from one non-empty tag name to another, the previous element and its content MUST be destroyed immediately, without playing outros, and the new element and its content MUST be created with IntrosEnabled false, so that no intro plays for them. If an element that the `<svelte:element>` created with the new tag name is still being removed, no element is created: that element MUST be selected again as in [[ref:transition.svelte-element.reselect]].
- [[req:transition.svelte-element.toggle]] When the tag changes from a tag name to a nullish value, the element MUST be removed after its outros as for any removable unit; when it changes from a nullish value to a tag name, the intros of the new element MUST play as specified in [[ref:sec-intros]].
- [[req:transition.svelte-element.reselect]] When the tag changes from a nullish value to a tag name while an element that the `<svelte:element>` created with that tag name is being removed, that element MUST be selected again ([[ref:transition.outro.resume]]): it is kept, not recreated, and its transitions reverse or restart as for any removable unit. An element with another tag name that is being removed continues its outros, and a new element is created for the new tag name.

## Runtime semantics: hydration {#sec-transitions-hydration}

Hydration creates the transition managers of the elements that it adopts, as the client does when it creates them. With the default `intro` option, no intro plays during hydration ([[ref:transition.intro.hydrate-option]]); after hydration, transitions behave as on the client.
