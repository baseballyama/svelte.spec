import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.lifecycle.triggers', 'legacy.lifecycle.update-signals'],
	description: 'When a component mutates the value of its own prop, which the parent did not bind, its beforeUpdate and afterUpdate callbacks run',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		flushSync();
		logs.length = 0;
		const button = target.querySelector('button');
		button.click();
		flushSync();
		assert.equal(button.textContent, '2');
		assert.deepEqual(logs, ['before', 'after']);
	}
});
