import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.target-unchanged"],
	description: "Writing, adding and deleting through a state proxy leaves the original object unchanged (client only: the server does not create state proxies)",
	kind: 'runtime',
	modes: ['client'],

	test({ module, assert }) {
		assert.deepEqual(module.run(), ['{"a":1,"b":2,"list":[1]}', '{"a":10,"list":[],"c":3}']);
	}
});
