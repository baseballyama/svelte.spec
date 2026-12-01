import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.snapshot.structured-clone"],
	description: "Other objects are structured-cloned",
	kind: 'runtime',

	test({ module, assert }) {
		assert.deepEqual(module.run(), [true, 1, true, 2, true, 5, null, 'bigint']);
	},

	testServer({ module, assert }) {
		assert.deepEqual(module.run(), [true, 1, true, 2, true, 5, null, 'bigint']);
	}
});
