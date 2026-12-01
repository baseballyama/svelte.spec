import { defineTest } from '#harness';

export default defineTest({
	spec: ['untrack.throws'],
	description: 'An exception thrown by fn propagates out of untrack, and tracking is restored',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		const [a, c] = target.querySelectorAll('button');
		a.click();
		flushSync();
		c.click();
		flushSync();
		assert.deepEqual(logs, ['caught x', 'effect 0', 'caught x', 'effect 1']);
	}
});
