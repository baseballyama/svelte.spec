import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.set-non-writable"],
	description: "Assigning a non-writable, non-configurable property its current value does not throw; assigning another value throws a TypeError (client only: the server does not create state proxies)",
	kind: 'runtime',
	modes: ['client'],

	test({ module, assert }) {
		assert.deepEqual(module.run(), ['same ok', 'other TypeError']);
	}
});
