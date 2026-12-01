import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.array.methods"],
	description: "Mutating array methods give the same contents on an array state proxy as on an ordinary array",
	kind: 'runtime',

	test({ module, assert }) {
		assert.deepEqual(module.run(), [true, true, true, true, true, true, true, true, true]);
	},

	testServer({ module, assert }) {
		assert.deepEqual(module.run(), [true, true, true, true, true, true, true, true, true]);
	}
});
