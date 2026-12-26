import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.ownkeys-order","state.proxy.set-inherited-key"],
	description: "A key that was added through the proxy is enumerated although the target inherits a property with that name (expected failure: the reference leaves it out) (client only: the server does not create state proxies)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert }) {
		assert.deepEqual(module.run(), [['a', 'toString'], 1, ['a', 'valueOf'], 2]);
	}
});
