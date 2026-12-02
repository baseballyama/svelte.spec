import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.equality'],
	description: 'Assigning -0 to 0, null to null, undefined to undefined or an equal string does not invalidate the binding; assigning the same function does',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const initial = [['zero', 0], ['nil', null], ['undef', undefined], ['str', 'x'], ['fn', 'function']];
		assert.deepEqual(logs, initial);
		const [zero, same, fn] = target.querySelectorAll('button');
		zero.click();
		same.click();
		flushSync();
		assert.deepEqual(logs, initial);
		fn.click();
		flushSync();
		assert.deepEqual(logs, [...initial, ['fn', 'function']]);
	}
});
