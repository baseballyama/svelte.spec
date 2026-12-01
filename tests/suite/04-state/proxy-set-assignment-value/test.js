import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.set-assignment-value"],
	description: "An assignment to a property of a state proxy evaluates to its right operand (client only: the server does not create state proxies)",
	kind: 'runtime',
	modes: ['client'],

	test({ module, assert }) {
		assert.deepEqual(module.run(), [true, true]);
	}
});
