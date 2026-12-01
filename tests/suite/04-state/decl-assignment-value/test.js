import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.decl.assignment-value", "state.decl.write"],
	description: "An assignment to a $state variable evaluates to the stored value, which is a state proxy for a plain object; logical assignments proxy too (client only: proxies are not created on the server)",
	kind: 'runtime',
	modes: ['client'],

	test({ module, assert }) {
		assert.deepEqual(module.run(), {
			resultIsStored: true,
			storedIsProxy: true,
			nullishIsStored: true,
			nullishIsProxy: true,
			rawIsObject: true
		});
	}
});
