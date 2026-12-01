import { defineTest } from '#harness';

export default defineTest({
	spec: ['untrack.nested'],
	description: 'untrack calls nest; after the outermost untrack returns, reads are tracked again',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		const [a, b, c] = target.querySelectorAll('button');
		a.click();
		flushSync();
		b.click();
		flushSync();
		c.click();
		flushSync();
		assert.deepEqual(logs, ['effect 0', 'effect 1']);
	}
});
