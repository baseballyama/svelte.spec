import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.set.self-invalidation.nested'],
	description: 'A write that a child effect makes, while its parent runs, to a signal that the parent reads afterwards runs the parent again, also when the previous run of the parent read the signal',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['run 1 0', 'run 2 5', 'run 3 5']);
	}
});
