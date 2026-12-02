import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-document.bind.active-element'],
	description: 'Removing the focused element from the DOM does not throw; focus moving away updates the binding (client and hydrate only: focus is a client feature)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	async test({ target, document, flushSync, assert }) {
		const [output] = target.querySelectorAll('output');
		const button = target.querySelector('button');
		button.focus();
		flushSync();
		assert.equal(output.textContent, 'button');
		button.click();
		flushSync();
		await new Promise((r) => setTimeout(r, 0));
		assert.equal(target.querySelector('button'), null);
		document.dispatchEvent(new window.FocusEvent('focusout', { relatedTarget: null }));
		flushSync();
		assert.equal(output.textContent, 'body');
	}
});
