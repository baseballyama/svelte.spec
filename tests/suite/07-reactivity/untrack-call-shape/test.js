import { defineTest } from '#harness';

export default defineTest({
	spec: ['untrack.returns'],
	description: 'untrack(fn) calls fn exactly once, with no arguments, and returns its result unchanged (undefined when fn returns nothing; the same object when it returns one), also outside any reaction',
	kind: 'runtime',
	test({ assert, logs }) {
		assert.deepEqual(logs, ['args 0', 'calls 1 undefined true']);
	},
	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['args 0', 'calls 1 undefined true']);
	}
});
