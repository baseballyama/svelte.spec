import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.derived.memo', 'reactivity.inv.memoization'],
	description: 'A derived is evaluated at most once while none of its dependencies changes, even when read outside any reaction',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		const [read, other, inc] = target.querySelectorAll('button');
		read.click();
		read.click();
		other.click();
		flushSync();
		read.click();
		assert.deepEqual(logs, ['evaluate 0', 'read 0 0', 'read 0 0', 'read 0 0']);
		inc.click();
		read.click();
		assert.deepEqual(logs.slice(4), ['evaluate 1', 'read 1 1']);
	}
});
