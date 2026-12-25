import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.each-item-transitive'],
	description: 'A statement that assigns a member of an implicitly declared binding does not replace the statement that assigns the binding',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [1, 2]);
	}
});
