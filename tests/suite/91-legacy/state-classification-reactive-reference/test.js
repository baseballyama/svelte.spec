import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.classification'],
	description: 'A binding referenced in a reactive statement and updated anywhere is legacy state: an assignment inside a function re-runs the statement',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['n', 0], ['n', 1]]);
	}
});
