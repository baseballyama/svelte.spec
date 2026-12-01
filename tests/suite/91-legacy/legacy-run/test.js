import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.run'],
	description: 'run executes its function before the DOM is updated, and again (before the DOM update) whenever state it read changes',
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert, logs, flushSync }) {
		assert.deepEqual(logs, [['run', 1, 'no dom']]);
		const [a, b] = target.querySelectorAll('button');
		b.click();
		flushSync();
		assert.deepEqual(logs, [['run', 1, 'no dom']]);
		a.click();
		flushSync();
		assert.deepEqual(logs, [['run', 1, 'no dom'], ['run', 2, '1']]);
	}
});
