import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.equality'],
	description: 'Assigning an equal primitive (including NaN to NaN) does not invalidate the variable',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, [['count', 0], ['value', NaN]]);
		const [same, nan, other] = target.querySelectorAll('button');
		same.click();
		nan.click();
		flushSync();
		assert.deepEqual(logs, [['count', 0], ['value', NaN]]);
		other.click();
		flushSync();
		assert.deepEqual(logs, [['count', 0], ['value', NaN], ['count', 1]]);
	}
});
