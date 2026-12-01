import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.value.focused-programmatic'],
	description: 'A focused input is rewritten when its bound value is changed by other code (a keydown handler), not by the binding',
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
	}
});
