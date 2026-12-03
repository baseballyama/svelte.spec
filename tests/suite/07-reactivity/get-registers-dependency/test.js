import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.get.tracks', 'reactivity.inv.no-lost-updates'],
	description: 'An effect re-runs when a signal it read changes, and not when an unrelated signal changes',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		const [a, b] = target.querySelectorAll('button');
		b.click();
		flushSync();
		assert.deepEqual(logs, ['a 0']);
		a.click();
		flushSync();
		assert.deepEqual(logs, ['a 0', 'a 1']);
	}
});
