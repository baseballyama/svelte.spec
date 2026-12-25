import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.get.tracks', 'untrack.reads'],
	description: 'A source read by an effect is its dependency also when a derived that the effect has read before, untracked, read it and threw (from the Svelte test derived-throw-untrack)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, [0]);
		flushSync(() => target.querySelector('button').click());
		assert.deepEqual(logs, [0, 1]);
	}
});
