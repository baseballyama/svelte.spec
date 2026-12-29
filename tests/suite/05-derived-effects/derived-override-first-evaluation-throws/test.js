import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.override', 'derived.override.reset'],
	description: 'The first use of a derived is an assignment, and its evaluation throws: the assignment does not throw and sets the value, until a dependency of that evaluation changes (client only: on the server a module has no reactive graph to check)',
	kind: 'runtime',
	modes: ['client'],
	test({ module, assert }) {
		assert.deepEqual(module.run(), [5, 0]);
	}
});
