import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.descriptor"],
	description: "Getting the descriptor of a property that was added through a proxy whose target is not extensible throws a TypeError (client only: the server does not create state proxies)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert }) {
		assert.deepEqual(module.run(), [2, true]);
	}
});
