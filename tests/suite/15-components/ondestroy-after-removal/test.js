import { defineTest } from '#harness';

export default defineTest({
	spec: ['lifecycle.ondestroy.after-removal'],
	description: 'When an instance is destroyed without an outro, its DOM nodes are removed before its onMount cleanups and onDestroy callbacks run',
	kind: 'runtime',
	html: '<button>hide</button><p>child</p>',

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['mount true', 'cleanup false', 'destroy false']);
	}
});
