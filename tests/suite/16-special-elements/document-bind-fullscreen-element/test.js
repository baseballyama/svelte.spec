import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-document.bind.fullscreen-element'],
	description: 'bind:fullscreenElement reads document.fullscreenElement on instantiation and after fullscreenchange events',
	kind: 'runtime',
	ssrHtml: '<output>initial</output>',
	test({ target, document, flushSync, assert }) {
		const output = target.querySelector('output');
		assert.equal(output.textContent, String(document.fullscreenElement));
		Object.defineProperty(document, 'fullscreenElement', { value: document.body, configurable: true });
		try {
			assert.equal(output.textContent === String(document.fullscreenElement), false);
			document.dispatchEvent(new window.Event('fullscreenchange'));
			flushSync();
			assert.equal(output.textContent, String(document.fullscreenElement));
		} finally {
			delete document.fullscreenElement;
		}
	}
});
