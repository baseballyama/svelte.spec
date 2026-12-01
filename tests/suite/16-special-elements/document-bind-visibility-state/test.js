import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-document.bind.visibility-state'],
	description: 'bind:visibilityState reads document.visibilityState on instantiation and after visibilitychange events',
	kind: 'runtime',
	ssrHtml: '<output>initial</output>',
	test({ target, document, flushSync, assert }) {
		const output = target.querySelector('output');
		assert.equal(output.textContent, String(document.visibilityState));
		Object.defineProperty(document, 'visibilityState', { value: 'hidden', configurable: true });
		try {
			assert.equal(output.textContent === String(document.visibilityState), false);
			document.dispatchEvent(new window.Event('visibilitychange'));
			flushSync();
			assert.equal(output.textContent, String(document.visibilityState));
		} finally {
			delete document.visibilityState;
		}
	}
});
