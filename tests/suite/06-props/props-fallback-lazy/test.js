import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.fallback.lazy'],
	description: 'The fallback expression is not evaluated when a value is passed',
	kind: 'runtime',
	html: '<p>given</p><p>fallback</p>',

	test({ assert, logs }) {
		assert.deepEqual(logs, ['fallback for b']);
	},

	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['fallback for b']);
	}
});
