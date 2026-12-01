import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.equality.nan'],
	description: 'Equality is ===, so writing NaN over NaN counts as a change and re-runs dependent effects',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		button.click();
		flushSync();
		assert.deepEqual(logs, ['run 1', 'run 2', 'run 3']);
	}
});
