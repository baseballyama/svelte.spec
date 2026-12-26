import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.component-exports"],
	description: "A user Proxy of the exports object of a component whose handler does not define has is not proxied either (client only: mount is a client API)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert, target }) {
		assert.deepEqual(module.run(target), [true, 'hi']);
	}
});
