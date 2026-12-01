import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-document.bind.pointer-lock-element'],
	description: 'bind:pointerLockElement reads document.pointerLockElement on instantiation and after pointerlockchange events',
	kind: 'runtime',
	ssrHtml: '<output>initial</output>',
	test({ target, document, flushSync, assert }) {
		const output = target.querySelector('output');
		assert.equal(output.textContent, String(document.pointerLockElement));
		Object.defineProperty(document, 'pointerLockElement', { value: document.body, configurable: true });
		try {
			assert.equal(output.textContent === String(document.pointerLockElement), false);
			document.dispatchEvent(new window.Event('pointerlockchange'));
			flushSync();
			assert.equal(output.textContent, String(document.pointerLockElement));
		} finally {
			delete document.pointerLockElement;
		}
	}
});
