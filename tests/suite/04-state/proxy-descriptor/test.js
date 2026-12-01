import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.descriptor"],
	description: "Own property descriptors of a state proxy report current values; added properties are writable, enumerable and configurable (client only: the server does not create state proxies)",
	kind: 'runtime',
	modes: ['client'],

	test({ module, assert }) {
		assert.deepEqual(module.run(), [{ value: 2, writable: true, enumerable: true, configurable: true }, { value: 3, writable: true, enumerable: true, configurable: true }, true, false]);
	}
});
