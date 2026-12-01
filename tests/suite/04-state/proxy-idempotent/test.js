import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.idempotent"],
	description: "A state proxy passed to $state, assigned to state or to a property is stored as is (client only: the server does not create state proxies)",
	kind: 'runtime',
	modes: ['client'],

	test({ module, assert }) {
		assert.deepEqual(module.run(), [true, true, true]);
	}
});
