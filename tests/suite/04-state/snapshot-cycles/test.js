import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.snapshot.cycles"],
	description: "Cycles are preserved in the copy",
	kind: 'runtime',

	test({ module, assert }) {
		assert.deepEqual(module.run(), [true, true, true]);
	},

	testServer({ module, assert }) {
		assert.deepEqual(module.run(), [true, true, true]);
	}
});
