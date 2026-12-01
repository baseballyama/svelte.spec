import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.lifecycle.triggers'],
	description: 'The callbacks run when any state of the component changes, but not when a variable that is not state is assigned',
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert, flushSync, logs }) {
		logs.length = 0;
		const [a, other] = target.querySelectorAll('button');
		other.click();
		flushSync();
		assert.deepEqual(logs, []);
		a.click();
		flushSync();
		assert.deepEqual(logs, ['before', 'after']);
	}
});
