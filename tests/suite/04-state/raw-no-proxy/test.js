import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.raw.no-proxy"],
	description: "$state.raw stores values as is, initially and on reassignment",
	kind: 'runtime',

	test({ module, assert }) {
		assert.deepEqual(module.run(), [true, true]);
	},

	testServer({ module, assert }) {
		assert.deepEqual(module.run(), [true, true]);
	}
});
