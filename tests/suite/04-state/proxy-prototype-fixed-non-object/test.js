import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.prototype-fixed"],
	description: "A prototype that is neither an Object nor null is rejected with a TypeError by Object.setPrototypeOf and Reflect.setPrototypeOf themselves (client only: the server does not create state proxies)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert }) {
		assert.deepEqual(module.run(), [true, true, true, true, true, true]);
	}
});
