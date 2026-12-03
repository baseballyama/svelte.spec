import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.value.focused-programmatic'],
	description: 'A focused input is rewritten when its bound value is changed by other code (a keydown handler), not by the binding, before and after the user typed into it',
	kind: 'runtime',
	ssrHtml: '<input value="1" /><output>1</output>',

	test({ target, assert, flushSync }) {
		const [input] = target.querySelectorAll('input');
		const [output] = target.querySelectorAll('output');
		input.focus();
		assert.equal(window.document.activeElement, input);
		input.dispatchEvent(new window.KeyboardEvent('keydown', { key: 'ArrowUp', bubbles: true }));
		flushSync();
		assert.equal(input.value, '2');
		assert.equal(output.textContent, '2');

		// after the user typed (the binding assigned the bound value), a later change by other code is written too
		input.value = '5';
		input.dispatchEvent(new window.Event('input', { bubbles: true }));
		flushSync();
		assert.equal(output.textContent, '5');
		input.dispatchEvent(new window.KeyboardEvent('keydown', { key: 'ArrowUp', bubbles: true }));
		flushSync();
		assert.equal(input.value, '6');
		assert.equal(output.textContent, '6');
	}
});
