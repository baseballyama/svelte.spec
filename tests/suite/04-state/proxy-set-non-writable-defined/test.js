import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.set-non-writable"],
	description: "Assigning a non-writable property of the target stores the value once the property was defined or deleted through the proxy, and has no effect before (client only: the server does not create state proxies)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert }) {
		assert.deepEqual(module.run(), [3, 4, 1]);
	}
});
