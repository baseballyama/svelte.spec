import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.lifecycle.immutable-props', 'legacy.immutable.equality'],
	description: 'In a child that is not immutable, a mutation of a prop object by an immutable parent does not run the callbacks, because it invalidates nothing; a different object does',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		flushSync();
		const [mutate, copy] = target.querySelectorAll('button');
		logs.length = 0;
		mutate.click();
		flushSync();
		assert.deepEqual(logs, []);
		copy.click();
		flushSync();
		assert.deepEqual(logs, ['before', 'after']);
		assert.equal(target.querySelector('p').textContent, '2');
	}
});
