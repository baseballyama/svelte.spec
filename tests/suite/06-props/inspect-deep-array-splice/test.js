import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.with.update', 'inspect.deep'],
	description: 'An array splice is observed by the inspected expressions as one change: they run once, on the final array, and never see a partially updated array (ported from runtime-runes/inspect-deep-array; no server mode: the test clicks a button)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['init', [1, 2, 3, 7]], ['update', [2, 3, 7]]]);
	}
});
