import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.once-per-flush'],
	description: 'A statement runs once for the changes made before the flush, and runs again in the same flush when a later effect (a child statement writing a bound prop) changes a dependency',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		logs.length = 0;
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['parent', 1, 0], ['parent', 1, 10]]);
	}
});
