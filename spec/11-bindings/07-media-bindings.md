---
id: sec-bind-media
title: Media and image bindings
---

This clause specifies the bindings of `audio` and `video` elements ([HTMLMediaElement](https://html.spec.whatwg.org/multipage/media.html#htmlmediaelement)), the size bindings of `video`, and the natural size bindings of `img`. None of them is rendered on the server ([[ref:sec-bind-server]]).

## Read-only media bindings {#sec-bind-media-read-only}

A **time range array** for a TimeRanges object r is a new Array that contains, for each index i from 0 to r.length − 1, a new ordinary object `{ start: r.start(i), end: r.end(i) }`.

The read-only media bindings assign, when they are set up and after each of the listed events, the listed value:

| Binding | Events | Value assigned |
|---|---|---|
| `duration` | `durationchange` | the duration property |
| `buffered` | `loadedmetadata`, `progress`, `timeupdate`, `seeking` | a time range array of the buffered property, only if it differs from the last assigned array (by length, or by the start or end of a range) |
| `seekable` | `loadedmetadata` | a time range array of the seekable property |
| `played` | `timeupdate` | a time range array of the played property |
| `seeking` | `seeking`, `seeked` | the seeking property |
| `ended` | `timeupdate`, `ended` | the ended property |
| `readyState` | `loadedmetadata`, `loadeddata`, `canplay`, `canplaythrough`, `playing`, `waiting`, `emptied` | the readyState property |
| `videoWidth`, `videoHeight` | `resize` | the videoWidth or videoHeight property |

- [[req:bind.media.readonly-initial]] Each read-only media binding MUST assign its value when it is set up.
- [[req:bind.media.event-table]] Each read-only media binding, and `videoWidth` and `videoHeight`, MUST assign its value after each event listed for it in the table above, and only then.
> NOTE: HTML changes some of these properties without firing an event of the table, so the bound value can stay stale until the next listed event: reloading a media element (the load algorithm) resets `duration` to NaN without `durationchange`, `seeking` to false without `seeked`, and `videoWidth` and `videoHeight` to 0 without `resize`; changing the `loop` attribute at the end of playback changes `ended` without an event; and `readyState` can change without an event of the table (for example from HAVE_FUTURE_DATA to HAVE_CURRENT_DATA while paused). These are readings of HTML recorded by the Lean model of [[ref:sec-annex-d-render-rows-1112]], not tested (the test environment loads no media).

- [[req:bind.media.time-ranges]] The bindings `buffered`, `seekable` and `played` MUST assign time range arrays, not TimeRanges objects; `buffered` assigns a new array only when the ranges changed.

## Two-way media bindings {#sec-bind-media-two-way}

- [[req:bind.media.current-time]] `bind:currentTime`: when the binding is set up and whenever the bound value changes, if ToNumber of the bound value is not NaN and differs from the last value read or written by the binding, the binding MUST set the currentTime property to it. The binding MUST assign the currentTime property, when it differs from the last value read or written, after each `timeupdate` event and in an animation frame callback that the binding requests when it is set up. After each `timeupdate` event and in each such callback, the binding MUST cancel its pending animation frame request, if there is one, and request a new one if the media is not paused.
- [[req:bind.media.paused]] `bind:paused`: if the bound value is `undefined` or `null` when the binding is set up, the binding MUST assign the paused property. After `play`, `pause` and `canplay` events, the binding MUST assign the paused property if it differs from the last known value. In an effect (after the element has been inserted) that runs when the binding is set up and whenever the bound value changes, if ToBoolean of the bound value differs from the paused property, the binding MUST call `pause()` if it is true and `play()` otherwise; if the promise returned by `play()` rejects, the binding MUST assign `true` and rethrow the rejection reason (an unhandled rejection).

> NOTE: The media element load algorithm of HTML sets `paused` to true when a new source is loaded, and fires `emptied`, `abort` or `timeupdate` there, but neither `pause` nor (when the new source fails) `canplay`. A bound value that was false then stays false while the element is paused. This follows from the events that the requirement lists, which are those of the reference implementation (`media.js`). Similarly, `bind:naturalWidth` and `bind:naturalHeight` ([[ref:bind.natural-size]]) are not assigned again when the source of an `img` changes to one that fails, which fires `error` but not `load`. Both were found by the Lean model of [[ref:sec-annex-d-render-rows-1112-thr-covers]]; the conformance harness has no media loading to test them.
- [[req:bind.media.volume]] `bind:volume`: if the bound value is `undefined` or `null` when the binding is set up, the binding MUST assign the volume property; after each `volumechange` event it MUST assign the volume property; when it is set up and whenever the bound value changes, if ToNumber of the bound value is not NaN and differs from the volume property, it MUST set the volume property to it; when the setter throws, which it does for a value outside the range 0 to 1, the exception MUST be handled like any exception of an effect ([[ref:sec-reactivity-errors]]), and the property and the bound value keep their values.
- [[req:bind.media.muted]] `bind:muted`: if the bound value is `undefined` or `null` when the binding is set up, the binding MUST assign the muted property; after each `volumechange` event it MUST assign the muted property; when it is set up and whenever the bound value changes, it MUST set the muted property to ToBoolean of the bound value if they differ.
- [[req:bind.media.playback-rate]] `bind:playbackRate`: in an effect (after the element has been inserted, because inserting a media element resets its playback rate), when the binding is set up and whenever the bound value changes, if ToNumber of the bound value is not NaN and differs from the playbackRate property, the binding MUST set the playbackRate property to it. In a second effect, which runs after that one when the binding is set up, the binding MUST assign the playbackRate property once, and from then on after each `ratechange` event.

> NOTE: The second effect of [[ref:bind.media.playback-rate]] does not depend on the signals that the setter of the binding reads. In the reference implementation it does, so the setter is called again when they change ([[ref:sec-annex-f-playback-rate-setter-tracked]]).

> NOTE: The volume setter of HTML throws an `IndexSizeError` `DOMException` for a value outside the range 0 to 1 ([HTML](https://html.spec.whatwg.org/multipage/media.html#dom-media-volume)), which is the exception that [[ref:bind.media.volume]] mentions. In the reference implementation, `mount` throws when the initial value is out of range, and `flushSync()` throws for a later one, while the bound value keeps the value that was assigned.

> NOTE: `bind:volume` and `bind:muted` assign the element value at setup only when the bound value is nullish. `bind:playbackRate` always assigns the playback rate of the element once it has been inserted; a bound value whose ToNumber is NaN (such as `undefined` or `"abc"`) does not change the element and is replaced by its rate (1 by default).

## Image bindings {#sec-bind-image}

- [[req:bind.natural-size]] `bind:naturalWidth` and `bind:naturalHeight` on an `img` are BindProperty(img, the binding name, « `load` », accessors, read-only) ([[ref:sec-bindproperty]]): they assign the property when the binding is set up and after each `load` event.
