import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.get-deep"],
	description: "Nested plain objects are read as stable state proxies until the property is assigned (client only: the server does not create state proxies)",
	kind: 'runtime',
	modes: ['client'],

	test({ module, assert }) {
		assert.deepEqual(module.run(), [true, true, true, 2]);
	}
});
