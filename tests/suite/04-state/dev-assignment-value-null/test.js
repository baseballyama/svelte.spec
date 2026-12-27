import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.dev.assignment-value-stale'],
	description:
		'In development mode, the value of an assignment to a property that reads null afterwards is the right operand, and the check for a stale value does not throw (client only; expected failure: the reference throws a TypeError)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	test({ assert, logs }) {
		assert.deepEqual(logs, ['object']);
	}
});
