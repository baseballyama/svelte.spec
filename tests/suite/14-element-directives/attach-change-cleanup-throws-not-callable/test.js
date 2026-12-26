import { defineTest } from '#harness';

export default defineTest({
	spec: ['attach.change', 'attach.cleanup'],
	description: 'When the cleanup of the previous attachment throws and an error boundary destroys the element, a new value that is not callable is not called, and the boundary handles the exception of the cleanup',
	kind: 'runtime',
	isolate: true, // svelte 5.59.2 calls the new value and throws, which leaves the flush and leaves its batch behind (sec-annex-f-attach-after-cleanup-throw)
	html: '<button>change</button><p>content</p>',

	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>change</button> failed');
		assert.deepEqual(logs, [['onerror', 'boom']]);
	}
});
