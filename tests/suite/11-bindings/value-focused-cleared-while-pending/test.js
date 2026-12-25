import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.value.focused-deferred', 'bind.value.focused-programmatic'],
	description:
		'When an event handler clears the bound value while the update started by typing is still pending, the focused input is cleared (expected failure: the reference keeps the typed text because the write joins the batch of the binding; client and hydrate: focus is a client behavior)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },

	async test({ target, assert, tick }) {
		await tick();
		const [input] = target.querySelectorAll('input');
		input.focus();
		input.value = 'a';
		input.dispatchEvent(new window.InputEvent('input', { bubbles: true }));
		await tick();
		assert.equal(input.value, 'a');

		target.querySelector('button').click();
		await tick();
		await new Promise((resolve) => setTimeout(resolve));
		await tick();
		assert.equal(document.activeElement, input);
		assert.equal(target.querySelector('p').textContent, '');
		assert.equal(input.value, '');
	}
});
