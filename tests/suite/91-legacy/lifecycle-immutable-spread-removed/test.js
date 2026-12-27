import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.lifecycle.immutable-props', 'legacy.lifecycle.triggers'],
	description: 'The callbacks of an immutable component run when a prop becomes undefined because its property disappeared from a spread attribute',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		const [change, remove] = target.querySelectorAll('button');
		logs.length = 0;
		change.click();
		flushSync();
		assert.deepEqual(logs, ['before', 'after']);
		assert.equal(target.querySelector('p').textContent, '2');
		logs.length = 0;
		remove.click();
		flushSync();
		assert.equal(target.querySelector('p').textContent, 'none');
		assert.deepEqual(logs, ['before', 'after']);
	}
});
