import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.proxy.define-value'],
	description:
		'Object.defineProperty with a data descriptor on a key that is an accessor of the target replaces it without calling the setter (client only: the server does not create state proxies)',
	kind: 'runtime',
	modes: ['client'],

	test({ module, assert }) {
		assert.deepEqual(module.run(), [5, 0]);
	}
});
