import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.deps.created-in-reaction'],
	description: 'Without experimental.async, a derived created during the evaluation of another derived is not a dependency of it, even though the outer derived reads it: the outer derived is not re-evaluated after a write to the state the inner one reads. Effects only run on the client',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		assert.deepEqual(logs, ['outer eval', 'effect 2']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['outer eval', 'effect 2']);
	}
});
