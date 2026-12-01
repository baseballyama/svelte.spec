import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.immutable.props'],
	description: 'In an immutable component, a prop is considered changed only when its value is not the same object',
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert, flushSync, logs }) {
		const [mutate, copy] = target.querySelectorAll('button');
		mutate.click();
		flushSync();
		assert.deepEqual(logs, [['child saw', 0]]);
		copy.click();
		flushSync();
		assert.deepEqual(logs, [['child saw', 0], ['child saw', 1]]);
	}
});
