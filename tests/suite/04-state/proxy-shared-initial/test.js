import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.shared-initial"],
	description: "An object occurring twice in the initial value yields two independent proxies (client only: the server does not create state proxies)",
	kind: 'runtime',
	modes: ['client'],

	test({ module, assert }) {
		assert.deepEqual(module.run(), [true, 2, 1]);
	}
});
