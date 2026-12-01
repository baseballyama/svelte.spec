import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.delete-non-configurable"],
	description: "Deleting a non-configurable property of the target (a frozen object) through a state proxy throws a TypeError (client only: the server does not create state proxies)",
	kind: 'runtime',
	modes: ['client'],

	test({ module, assert }) {
		assert.equal(module.run(), true);
	}
});
