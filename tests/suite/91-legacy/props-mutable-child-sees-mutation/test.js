import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.object-change'],
	description: 'Without immutable, a prop whose object is mutated (and so invalidated) by the parent is considered changed',
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['child saw', 0], ['child saw', 1]]);
	}
});
