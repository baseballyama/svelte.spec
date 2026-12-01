import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.snapshot.plain-objects"],
	description: "Only own enumerable string keys are copied, getters become data properties, the copy is not frozen",
	kind: 'runtime',

	test({ module, assert }) {
		assert.deepEqual(module.run(), [true, 'a,g', 0, false, { value: 3, writable: true, enumerable: true, configurable: true }, false]);
	},

	testServer({ module, assert }) {
		assert.deepEqual(module.run(), [true, 'a,g', 0, false, { value: 3, writable: true, enumerable: true, configurable: true }, false]);
	}
});
