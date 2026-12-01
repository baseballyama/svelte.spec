import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.rerun', 'legacy.state.mutation'],
	description: 'Mutating a dependency of a reactive statement runs the statement again',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['obj', 0], ['obj', 1]]);
	}
});
