import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.set-inherited-key"],
	description: "Assigning a property named like an inherited one creates an own property (expected failure: the reference ignores the assignment) (client only: the server does not create state proxies)",
	kind: 'runtime',
	modes: ['client'],

	test({ module, assert }) {
		assert.deepEqual(module.run(), ['custom', 5, 'toString,constructor', true]);
	}
});
