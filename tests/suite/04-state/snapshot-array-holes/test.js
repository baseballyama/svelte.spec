import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.snapshot.array-holes"],
	description: "Holes of arrays are preserved",
	kind: 'runtime',

	test({ module, assert }) {
		assert.deepEqual(module.run(), [3, false, 3]);
	},

	testServer({ module, assert }) {
		assert.deepEqual(module.run(), [3, false, 3]);
	}
});
