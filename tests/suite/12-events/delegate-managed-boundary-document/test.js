import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.delegate.managed-boundary'],
	description: 'A managed listener of the document or the Window runs no delegated handler when an inner boundary has already handled the event, and runs those of the event path otherwise. Client modes only: events are not dispatched on the server',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],

	test({ window, assert, logs }) {
		const [x, y] = window.document.querySelectorAll('.outer button');
		x.click();
		assert.deepEqual(logs, ['button', 'section', 'document', 'window']);
		logs.length = 0;
		y.click();
		assert.deepEqual(logs, ['other button', 'outer', 'document', 'window']);
	}
});
