import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.value.focused-programmatic', 'bind.value.focused-deferred'],
	description: 'When an $effect changes the bound value of a focused input in response to the value the binding assigned, the input is rewritten with the new value (from the Svelte test binding-update-while-focused-2)',
	kind: 'runtime',
	ssrHtml: '<p>0</p><input type="number" value="0" />',

	test({ target, assert, flushSync }) {
		const [input] = target.querySelectorAll('input');
		const [p] = target.querySelectorAll('p');
		assert.equal(p.textContent, '2');
		assert.equal(input.value, '2');

		input.focus();
		input.value = '3';
		input.dispatchEvent(new window.InputEvent('input', { bubbles: true }));
		flushSync();
		assert.equal(input.value, '3');
		assert.equal(p.textContent, '3');

		input.value = '1';
		input.dispatchEvent(new window.InputEvent('input', { bubbles: true }));
		flushSync();
		assert.equal(input.value, '2');
		assert.equal(p.textContent, '2');

		input.value = '9';
		input.dispatchEvent(new window.InputEvent('input', { bubbles: true }));
		flushSync();
		assert.equal(input.value, '5');
		assert.equal(p.textContent, '5');
	}
});
