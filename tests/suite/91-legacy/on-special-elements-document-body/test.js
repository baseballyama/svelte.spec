import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.special-elements'],
	description: 'on: directives on svelte:window, svelte:document and svelte:body listen on the window, the document and the body, and are removed when the component is destroyed',
	kind: 'runtime',
	test({ target, assert, flushSync, logs, window }) {
		window.document.body.dispatchEvent(new window.Event('ping', { bubbles: true }));
		assert.deepEqual(logs, ['body', 'document', 'window']);
		target.querySelector('button').click();
		flushSync();
		window.document.body.dispatchEvent(new window.Event('ping', { bubbles: true }));
		assert.deepEqual(logs, ['body', 'document', 'window']);
	}
});
