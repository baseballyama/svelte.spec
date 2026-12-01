import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.proxy"],
	description: "Objects stored in a $state field are proxied; objects stored in a $state.raw field are not (client only: the server does not create proxies)",
	kind: 'runtime',
	modes: ['client'],

	test({ module, assert }) {
		assert.deepEqual(module.run(), [true, true, true, true]);
	}
});
