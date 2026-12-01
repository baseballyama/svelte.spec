import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.define-fixed"],
	description: "A data descriptor with absent attribute fields is accepted (client only: the server does not create state proxies)",
	kind: 'runtime',
	modes: ['client'],

	test({ module, assert }) {
		assert.deepEqual(module.run(), [1, 2, 'x,y']);
	}
});
