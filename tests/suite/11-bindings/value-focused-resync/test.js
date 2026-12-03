import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.value.resync', 'bind.runtime.function'],
	description: 'The resync after an input event also applies to a focused input: a function binding that uppercases what is typed shows the uppercased value (from the Svelte test binding-update-while-focused-3)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ target, assert, tick }) {
		const [input] = target.querySelectorAll('input');
		const [p] = target.querySelectorAll('p');
		input.focus();
		assert.equal(window.document.activeElement, input);

		input.value = 'Ab';
		input.dispatchEvent(new window.InputEvent('input', { bubbles: true }));
		await tick();
		await tick();
		assert.equal(input.value, 'AB');
		assert.equal(p.textContent, 'AB');

		input.value = 'ABc';
		input.dispatchEvent(new window.InputEvent('input', { bubbles: true }));
		await tick();
		await tick();
		assert.equal(input.value, 'ABC');
		assert.equal(p.textContent, 'ABC');
	}
});
