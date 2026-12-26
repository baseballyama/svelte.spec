import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.define-fixed"],
	description: "Object.freeze of a proxy throws a TypeError when a property was added or deleted through the proxy, since the keys of the proxy then violate an invariant (client only: the server does not create state proxies)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert }) {
		assert.deepEqual(module.run(), [true, true]);
	}
});
