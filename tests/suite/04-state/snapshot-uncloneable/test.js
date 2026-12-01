import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.snapshot.uncloneable"],
	description: "Uncloneable values are kept as is at their position (production mode)",
	kind: 'runtime',

	test({ module, assert }) {
		assert.deepEqual(module.run(), [true, true, true]);
	},

	testServer({ module, assert }) {
		assert.deepEqual(module.run(), [true, true, true]);
	}
});
