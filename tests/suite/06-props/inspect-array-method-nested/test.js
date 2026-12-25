import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.with.update', 'inspect.deep', 'inspect.array-method'],
	description: 'A sort whose comparator changes another state array is observed by $inspect as one change: the callback runs once, with the sorted array (no server mode: the test clicks a button)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['init', [3, 1, 2]], ['update', [1, 2, 3]]]);
	}
});
