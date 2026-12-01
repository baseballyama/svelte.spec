import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.define-value"],
	description: "Object.defineProperty with a basic descriptor behaves as an assignment: the value is proxied and key readers re-run (expected failure: the reference does neither for a new key) (client only: the server does not create state proxies)",
	kind: 'runtime',
	modes: ['client'],

	test({ module, assert }) {
		assert.deepEqual(module.run(), [['a', 'a,b'], true]);
	}
});
