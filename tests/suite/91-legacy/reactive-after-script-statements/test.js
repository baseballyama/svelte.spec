import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.initial-run', 'legacy.reactive.server'],
	description: 'Reactive statements run after the other statements of the instance script: a function called by the script sees implicitly declared bindings as undefined (ported from runtime-legacy/reactive-values-uninitialised)',
	kind: 'runtime',
	html: '<p>aca</p>'
});
