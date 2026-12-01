import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.non-proxyable"],
	description: "Primitives, class instances, objects with another prototype and built-in objects are not proxied",
	kind: 'runtime',

	test({ module, assert }) {
		assert.deepEqual(module.run(), [true, true, true, true, true, true, true, true, true, true, true, true]);
	},

	testServer({ module, assert }) {
		assert.deepEqual(module.run(), [true, true, true, true, true, true, true, true, true, true, true, true]);
	}
});
