import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.idempotent-wrapper"],
	description: "A user Proxy whose [[Has]] reaches a state proxy is treated as a state proxy and stored as is; a user Proxy of a plain object is proxied (client only: the server does not create state proxies)",
	kind: 'runtime',
	modes: ['client'],

	test({ module, assert }) {
		assert.deepEqual(module.run(), [true, true, false]);
	}
});
