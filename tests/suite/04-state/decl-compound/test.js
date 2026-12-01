import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.decl.compound"],
	description: "Compound assignments and update expressions on state variables follow ECMAScript semantics",
	kind: 'runtime',

	test({ module, assert }) {
		assert.deepEqual(module.run(), [1, 3, 3, 'ab', '2', 'bigint', 2, 1]);
	},

	testServer({ module, assert }) {
		assert.deepEqual(module.run(), [1, 3, 3, 'ab', '2', 'bigint', 2, 1]);
	}
});
