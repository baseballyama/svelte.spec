import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.derived.check-order', 'reactivity.inv.update-order'],
	description: 'Dependencies of a maybe-dirty reaction are checked in the order they were read and checking stops at the first that changed, so a derived the reaction no longer reads is not evaluated',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['name', 'show a', 'hidden']);
	}
});
