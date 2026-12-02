import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.value.number', 'bind.runtime.member', 'bind.value.resync'],
	description: 'A binding to an accessor property assigns through the setter; a value transformed by the setter is shown by the input (from the Svelte test bind-value-state)',
	kind: 'runtime',
	ssrHtml: '<input type="number" value="0" /><output>0</output>',

	async test({ target, assert, flushSync, tick }) {
		const [input] = target.querySelectorAll('input');
		const [output] = target.querySelectorAll('output');
		assert.equal(input.value, '0');
		input.value = '1';
		input.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.equal(input.value, '1');
		assert.equal(output.textContent, '1');

		input.value = '101';
		input.dispatchEvent(new window.Event('input'));
		flushSync();
		await tick();
		assert.equal(input.value, '100');
		assert.equal(output.textContent, '100');
	}
});
