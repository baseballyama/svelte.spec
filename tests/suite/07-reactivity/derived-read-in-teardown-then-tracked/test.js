import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.get.tracks', 'reactivity.inv.no-lost-updates'],
	description: 'A source read by an effect is its dependency also when a derived evaluated earlier in the same run, by a teardown, has read it (reduced from the Svelte test nested-untracked-derived-read)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync, logs }) {
		const [a, b] = target.querySelectorAll('button');
		assert.deepEqual(logs, [0]);
		flushSync(() => b.click());
		assert.deepEqual(logs, [0, 1]);
		flushSync(() => a.click());
		assert.deepEqual(logs, [0, 1, 3]);
		flushSync(() => b.click());
		assert.deepEqual(logs, [0, 1, 3, 4]);
	}
});
