import { defineTest } from '#harness';

export default defineTest({
	spec: ['untrack.reads', 'untrack.inv.untracked'],
	description: 'Signals read inside untrack() do not become dependencies of the running effect or derived',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		const [a, b] = target.querySelectorAll('button');
		b.click();
		flushSync();
		assert.deepEqual(logs, ['effect 0 0 0']);
		a.click();
		flushSync();
		assert.deepEqual(logs, ['effect 0 0 0', 'effect 1 1 2']);
	}
});
