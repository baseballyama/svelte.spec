import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.get.dedupe'],
	description: 'Reading the same signal several times in one run records one dependency; the effect runs once per change',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.deepEqual(logs, ['run 000', 'run 111']);
	}
});
