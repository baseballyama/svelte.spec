import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.array.length-coercion"],
	description: "Assigning -1 to the length of an array state proxy throws a RangeError and changes nothing, as for an ordinary array",
	kind: 'runtime',

	test({ module, assert }) {
		assert.deepEqual(module.run(), [true, 3, '[1,2,3]']);
	},

	testServer({ module, assert }) {
		assert.deepEqual(module.run(), [true, 3, '[1,2,3]']);
	}
});
