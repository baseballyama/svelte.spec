import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.get-missing", "state.proxy.set-notify", "state.proxy.ownkeys", "state.proxy.delete"],
	description: "Symbol keys and non-ASCII string keys of a state proxy are tracked like other keys (client only: the server has no effects)",
	kind: 'runtime',
	modes: ['client'],

	test({ module, assert }) {
		assert.deepEqual(module.run(), [
			'get undefined undefined',
			'keys 0 ',
			'get 1 undefined',
			'keys 1 ',
			'get 1 2',
			'keys 2 ключ 🎉',
			'get undefined 2',
			'keys 1 ключ 🎉'
		]);
	}
});
