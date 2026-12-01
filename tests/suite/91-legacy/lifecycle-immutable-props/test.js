import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.lifecycle.immutable-props'],
	description: 'In an immutable component, a mutation of a prop object by the parent does not run afterUpdate; a new object does. Without immutable, both do',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		const [mutate, copy] = target.querySelectorAll('button');
		logs.length = 0;
		mutate.click();
		flushSync();
		assert.deepEqual(logs, [['mut after', 1]]);
		logs.length = 0;
		copy.click();
		flushSync();
		assert.deepEqual(logs, [['imm after', 1], ['mut after', 1]]);
	}
});
