import { defineTest } from '#harness';

export default defineTest({
	spec: ['lifecycle.during-init'],
	description: 'onMount and onDestroy may be called from a function in another module, as long as it is called during component initialization',
	kind: 'runtime',
	html: '<button>hide</button><p>child</p>',

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['child mounted', 'child destroyed']);
	},

	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['child destroyed']);
	}
});
