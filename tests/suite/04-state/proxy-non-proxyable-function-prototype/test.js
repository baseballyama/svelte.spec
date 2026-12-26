import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.non-proxyable"],
	description: "A function is not proxied even if its prototype is Object.prototype (client only: the server does not create state proxies)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert }) {
		assert.deepEqual(module.run(), [true, true]);
	}
});
