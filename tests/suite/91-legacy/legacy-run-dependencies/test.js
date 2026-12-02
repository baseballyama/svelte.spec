import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.run'],
	description: 'run(fn) re-runs fn before the DOM is updated when a signal it read changes, and not when another signal changes',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs, mode }) {
		assert.deepEqual(logs, [['run', 1, null]]);
		const [a, b] = target.querySelectorAll('button');
		b.click();
		flushSync();
		assert.equal(logs.length, 1);
		a.click();
		flushSync();
		assert.deepEqual(logs[1], ['run', 2, '1']);
	}
});
