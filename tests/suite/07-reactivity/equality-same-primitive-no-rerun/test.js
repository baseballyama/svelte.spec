import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.equality.strict', 'reactivity.inv.equality-cutoff'],
	description: 'Writing a value strictly equal to the current one is not a change: dependent effects do not re-run',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		const [same, different] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['count 1', 'label a']);
		same.click();
		flushSync();
		assert.deepEqual(logs, ['count 1', 'label a']);
		different.click();
		flushSync();
		assert.deepEqual(logs, ['count 1', 'label a', 'count 2']);
	}
});
