import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.override.reset'],
	description: 'An assignment to a derived that no reaction depends on and whose dependency has changed evaluates it first, so a write to a dependency of that evaluation resets the assigned value (client only: without a render, server deriveds do not follow an assignment)',
	kind: 'runtime',
	modes: ['client'],
	isolate: true,
	test({ module, assert }) {
		assert.deepEqual(module.run(), [1, 99, 5]);
	}
});
