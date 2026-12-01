import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.prototype"],
	description: "A state proxy has the prototype of its target and Array.isArray reflects the target",
	kind: 'runtime',

	test({ module, assert }) {
		assert.deepEqual(module.run(), [true, true, false, true, true]);
	},

	testServer({ module, assert }) {
		assert.deepEqual(module.run(), [true, true, false, true, true]);
	}
});
