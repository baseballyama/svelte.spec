import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.has"],
	description: "Outside a reaction, the in operator on a state proxy reports own, added, deleted and inherited keys correctly",
	kind: 'runtime',

	test({ module, assert }) {
		assert.deepEqual(module.run(), [[true, false, true], [false, true, true]]);
	},

	testServer({ module, assert }) {
		assert.deepEqual(module.run(), [[true, false, true], [false, true, true]]);
	}
});
