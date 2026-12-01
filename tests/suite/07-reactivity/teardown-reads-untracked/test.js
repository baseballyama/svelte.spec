import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.get.teardown-untracked'],
	description: 'Reads made by a teardown function record no dependency',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		const [a, b] = target.querySelectorAll('button');
		a.click();
		flushSync();
		b.click();
		flushSync();
		assert.deepEqual(logs, ['effect 0', 'teardown 0', 'effect 1']);
	}
});
