import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.component-exports"],
	description: "The exports object of a mounted component is not proxied by $state (client only: mount is a client API)",
	kind: 'runtime',
	modes: ['client'],

	test({ module, assert, target }) {
		assert.deepEqual(module.run(target), [true, true, 'hi']);
	}
});
