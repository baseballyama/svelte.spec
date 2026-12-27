import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.lifecycle.triggers', 'legacy.lifecycle.update-signals'],
	description: 'When a component assigns its own prop, which the parent did not bind, its beforeUpdate and afterUpdate callbacks run, as for its other legacy state',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		flushSync();
		logs.length = 0;
		const button = target.querySelector('button');
		button.click();
		flushSync();
		assert.equal(button.textContent, '10');
		assert.deepEqual(logs, ['before', 'after']);
	}
});
