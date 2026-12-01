import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.lifecycle.triggers'],
	description: 'beforeUpdate and afterUpdate callbacks run again when a prop of the component changes',
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert, flushSync, logs }) {
		logs.length = 0;
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['before', 2], ['after', 2]]);
	}
});
