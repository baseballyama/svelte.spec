import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.value'],
	description: 'A store that has been replaced does not change the value of the store subscription, also when it still calls the subscriber for a value that it was setting',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '',

	test({ assert, logs }) {
		assert.deepEqual(logs, [1, 2, 2]);
	},
	testServer({ assert, logs }) {
		assert.deepEqual(logs, [1, 2, 2]);
	}
});
