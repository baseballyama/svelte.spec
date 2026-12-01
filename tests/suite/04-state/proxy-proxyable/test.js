import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.proxyable", "state.proxy.identity"],
	description: "Object literals, arrays, JSON.parse results and frozen plain objects are proxied (client only: the server does not create state proxies)",
	kind: 'runtime',
	modes: ['client'],

	test({ module, assert }) {
		assert.deepEqual(module.run(), [true, true, true, true, true, 1]);
	}
});
