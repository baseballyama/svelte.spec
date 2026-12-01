import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.lifecycle.before-update', 'legacy.lifecycle.after-update', 'legacy.lifecycle.order'],
	description: 'beforeUpdate runs before the DOM is created and before each update; afterUpdate runs after onMount and after each update',
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, ['init', ['before', 0, null], 'mount', ['after', 0, '0']]);
		logs.length = 0;
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['before', 1, '0'], ['after', 1, '1']]);
	}
});
