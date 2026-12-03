import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.proxy.define-value', 'state.array.truncate'],
	description:
		'Object.defineProperty(arr, "length", { value: 1 }) on an array state proxy sets the length as an assignment of length does, and re-runs the readers of the length (step 2 of StateProxyDefineOwnProperty; client only: the server does not create state proxies)',
	kind: 'runtime',
	modes: ['client'],

	test({ module, assert }) {
		assert.deepEqual(module.run(), [[3, 1], '[1]', 1]);
	}
});
