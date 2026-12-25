import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.override.reset'],
	description: 'An assignment to a derived that already holds an assigned value and whose dependency has changed evaluates it first, so a write to a dependency of that evaluation resets the assigned value (client only: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client'],
	isolate: true,
	test({ module, assert }) {
		assert.deepEqual(module.run(), [1, 98, 99, 5]);
	}
});
