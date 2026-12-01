import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.snapshot.copy"],
	description: "A snapshot is a plain copy that does not follow later changes",
	kind: 'runtime',

	test({ module, assert }) {
		assert.deepEqual(module.run(), [true, true, true, '{"list":[1,{"n":2}]}']);
	},

	testServer({ module, assert }) {
		assert.deepEqual(module.run(), [true, true, true, '{"list":[1,{"n":2}]}']);
	}
});
