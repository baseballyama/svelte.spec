import { defineTest } from '#harness';

export default defineTest({
	spec: ['untrack.reads', 'reactivity.inv.derived-value'],
	description: 'A derived read inside untrack is not a dependency, but the read still returns the value computed from the current values',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const [a, trigger] = target.querySelectorAll('button');
		a.click();
		flushSync();
		assert.deepEqual(logs, ['effect 2']);
		trigger.click();
		flushSync();
		assert.deepEqual(logs, ['effect 2', 'effect 4']);
	}
});
