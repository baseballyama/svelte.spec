import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.unmount.outro-none'],
	description: 'unmount with outro: true of content without outro transitions removes it synchronously and returns an already resolved promise (no server mode: the behavior is exercised by client code run from an event handler)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>go</button><div></div>',

	async test({ target, assert, logs }) {
		target.querySelector('button').click();
		await Promise.resolve();
		await Promise.resolve();
		assert.deepEqual(logs, ['removed true', 'resolved', 'microtask']);
	}
});
