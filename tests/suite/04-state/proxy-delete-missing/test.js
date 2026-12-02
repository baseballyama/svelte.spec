import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.delete"],
	description: "Deleting a key that the proxy never had returns true and does not re-run readers of the keys (client only: the server has no effects)",
	kind: 'runtime',
	modes: ['client'],

	test({ module, assert }) {
		assert.deepEqual(module.run(), [true, ['a']]);
	}
});
