import { defineTest } from '#harness';

export default defineTest({
	spec: ['debug.invalid-arguments', 'ts.erase.expressions'],
	description: 'A TypeScript-only wrapper around an argument of a debug tag is removed before the argument is checked (expected to fail on the reference, which checks the argument with its wrapper)',
	kind: 'runtime',
	test: ({ assert, logs }) => {
		assert.deepEqual(logs, [{ y: 1 }, { y: 1 }]);
	},
	testServer: ({ assert, logs }) => {
		assert.deepEqual(logs, [{ y: 1 }, { y: 1 }]);
	}
});
