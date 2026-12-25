import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.owned.effect'],
	description:
		'An effect that creates a SvelteDate, reads it through a derived and then itself, and writes it is not scheduled again (client and hydrate: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ assert, flushSync, logs }) {
		flushSync();
		assert.deepEqual(logs, [[1, 1]]);
	}
});
