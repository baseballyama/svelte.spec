import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.field.private-receiver', 'state.field.reactive'],
	description: 'A read of a private state field of another instance in a constructor is tracked by the reaction that runs the constructor (no server mode: effects do not run)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test: ({ target, assert, flushSync, logs }) => {
		assert.deepEqual(logs, ['1 1']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['1 1', '2 2']);
	}
});
