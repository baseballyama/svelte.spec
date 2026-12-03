import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.derived.lazy', 'reactivity.derived.unread-not-evaluated', 'reactivity.inv.memoization'],
	description: 'A derived is not evaluated when created nor when its dependencies change, only when read',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		const [inc, read] = target.querySelectorAll('button');
		inc.click();
		flushSync();
		inc.click();
		flushSync();
		assert.deepEqual(logs, []);
		read.click();
		assert.deepEqual(logs, ['evaluate 2', 'read 2']);
	}
});
