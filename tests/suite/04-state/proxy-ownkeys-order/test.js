import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.ownkeys-order"],
	description: "Keys of the target come first in target order, then added keys (client only: the server does not create state proxies)",
	kind: 'runtime',
	modes: ['client'],

	test({ module, assert }) {
		assert.deepEqual(module.run(), ['a,c', 'b,a,c', 'b,a,c', '0,1,2', '{"b":4,"a":2,"c":3}']);
	}
});
