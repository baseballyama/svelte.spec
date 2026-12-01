import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.not-callable'],
	description: 'A $derived.by declaration whose argument is not callable succeeds; each read of the derived throws a TypeError',
	kind: 'runtime',
	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['declared', true, true]);
	},
	test({ assert, logs }) {
		assert.deepEqual(logs, ['declared', true, true]);
	}
});
