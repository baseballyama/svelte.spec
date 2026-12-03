import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.proxy.define-value', 'state.array.truncate'],
	description:
		'Object.defineProperty(arr, "length", { value: 1 }) on an array state proxy makes the elements at the removed indices absent, as an assignment of length does (step 2 of StateProxyDefineOwnProperty; expected failure: the reference only stores the length; client only: the server does not create state proxies)',
	kind: 'runtime',
	modes: ['client'],

	test({ module, assert }) {
		assert.deepEqual(module.run(), [1, false, undefined, ['0']]);
	}
});
