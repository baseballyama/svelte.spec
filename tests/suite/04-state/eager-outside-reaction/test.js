import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.eager.outside-reaction"],
	description: "Outside a reaction, $state.eager(e) is the value of e",
	kind: 'runtime',

	test({ module, assert }) {
		assert.deepEqual(module.run(), [2, 10]);
	},

	testServer({ module, assert }) {
		assert.deepEqual(module.run(), [2, 10]);
	}
});
