import { defineTest } from '#harness';

export default defineTest({
	spec: ['attach.change', 'attach.cleanup'],
	description: 'When the cleanup of the previous attachment throws and an error boundary that handles the exception destroys the element, the new attachment is not called',
	kind: 'runtime',
	html: '<button>change</button><p>content</p>',

	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>change</button> failed');
		assert.deepEqual(logs, ['first', 'cleanup first', ['onerror', 'boom']]);
	}
});
