import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.proxy.define-value'],
	description:
		'Object.defineProperty with a data descriptor on an existing key of a state proxy stores the value as a state proxy and re-runs the readers of the key; the object given as the value is not modified by later writes through the proxy (client only: the server does not create state proxies)',
	kind: 'runtime',
	modes: ['client'],

	test({ module, assert }) {
		assert.deepEqual(module.run(), [[1, 2, 3], true, 2]);
	}
});
