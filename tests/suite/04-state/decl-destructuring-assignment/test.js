import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.decl.destructuring-assignment"],
	description: "A destructuring assignment to $state variables stores each assigned plain object or array as a state proxy; the assigned objects are not changed (client only: the server does not create state proxies)",
	kind: 'runtime',
	modes: ['client'],

	test({ module, assert }) {
		assert.deepEqual(module.run(), [false, false, 1, 2, 1, 2]);
	}
});
