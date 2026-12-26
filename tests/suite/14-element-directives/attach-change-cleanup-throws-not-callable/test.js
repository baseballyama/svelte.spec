import { defineTest } from '#harness';

export default defineTest({
	spec: ['attach.change', 'attach.cleanup'],
	description: 'When the cleanup of the previous attachment throws and an error boundary destroys the element, a new value that is not callable is not called, and the boundary handles the exception of the cleanup',
	kind: 'runtime',
	html: '<button>change</button><p>content</p>',

	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>change</button> failed');
		assert.deepEqual(logs, [['onerror', 'boom']]);
	}
});
