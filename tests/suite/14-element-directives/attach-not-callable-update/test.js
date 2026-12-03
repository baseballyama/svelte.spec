import { defineTest } from '#harness';

export default defineTest({
	spec: ['attach.not-callable', 'attach.change'],
	description: 'When the attachment expression changes from a function to a truthy value that is not callable, the cleanup of the previous attachment runs and then a TypeError is thrown from the effect, which an error boundary handles (client modes only: the server does not apply attachments)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>break</button><div></div>',
	test({ target, assert, logs, flushSync }) {
		assert.deepEqual(logs, ['attach']);
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>failed</p>');
		assert.deepEqual(logs, ['attach', 'cleanup', ['error', true]]);
	}
});
