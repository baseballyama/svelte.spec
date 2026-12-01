import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.fallback.init', 'props.fallback.lazy'],
	description: 'A fallback is evaluated during initialization when the prop is undefined, even if the prop is never read; it is not evaluated when a value is passed',
	kind: 'runtime',
	html: '',

	test({ assert, logs }) {
		assert.deepEqual(logs, ['fallback evaluated']);
	},

	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['fallback evaluated']);
	}
});
