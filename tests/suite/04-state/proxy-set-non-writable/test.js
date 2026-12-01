import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.set-non-writable"],
	description: "Writing a non-writable property of the target has no effect; for a non-configurable one the Proxy invariant makes it throw a TypeError (client only: the server does not create state proxies)",
	kind: 'runtime',
	modes: ['client'],

	test({ module, assert }) {
		assert.deepEqual(module.run(), [1, true, 1]);
	}
});
