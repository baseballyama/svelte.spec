import { defineTest } from '#harness';

export default defineTest({
	spec: ['debug.rerun'],
	description: 'Several changes of the arguments of a debug tag in one flush cause a single new log',
	kind: 'runtime',

	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [{ a: 1, b: 1 }, { a: 3, b: 2 }]);
	}
});
