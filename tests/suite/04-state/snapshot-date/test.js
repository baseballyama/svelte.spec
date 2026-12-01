import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.snapshot.date"],
	description: "A Date is copied",
	kind: 'runtime',

	test({ module, assert }) {
		assert.deepEqual(module.run(), [true, true, 5]);
	},

	testServer({ module, assert }) {
		assert.deepEqual(module.run(), [true, true, 5]);
	}
});
