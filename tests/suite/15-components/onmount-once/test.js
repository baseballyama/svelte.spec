import { defineTest } from '#harness';

export default defineTest({
	spec: ['lifecycle.onmount.untracked'],
	description: 'An onMount callback runs once; state read inside it is not tracked',
	kind: 'runtime',
	html: '<button>0</button>',

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['mount', 0]]);
	}
});
