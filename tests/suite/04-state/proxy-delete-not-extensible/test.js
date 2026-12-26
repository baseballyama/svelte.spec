import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.delete-non-configurable"],
	description: "Deleting a configurable own property of a target that is not extensible throws a TypeError (client only: the server does not create state proxies)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert }) {
		assert.deepEqual(module.run(), true);
	}
});
