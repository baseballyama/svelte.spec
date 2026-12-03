import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.proxy.delete'],
	description:
		'Deleting a key that is absent but was read before (so it has a source, step 4 of StateProxyDelete) returns true and re-runs the readers of the keys (client only: the server has no effects)',
	kind: 'runtime',
	modes: ['client'],

	test({ module, assert }) {
		assert.deepEqual(module.run(), [true, ['a', 'a'], false]);
	}
});
