import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.deps.created-in-reaction'],
	description: 'With experimental.async, a derived created during the evaluation of another derived and read by it is a dependency of it. Effects only run on the client',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },
	test({ assert, target, logs, flushSync }) {
		assert.deepEqual(logs, ['outer eval', 'effect 2']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['outer eval', 'effect 2', 'outer eval', 'effect 4']);
	}
});
