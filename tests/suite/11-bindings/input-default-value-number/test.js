import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.value.default-value', 'bind.value.form-reset', 'bind.value.number'],
	description: 'For a number input, the value taken from defaultValue at setup and at a form reset is converted to a number',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ target, assert, flushSync }) {
		const [input] = target.querySelectorAll('input');
		const [seven, reset] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.equal(output.textContent, 'number:5');
		seven.click();
		flushSync();
		assert.equal(input.value, '7');
		reset.click();
		await Promise.resolve();
		flushSync();
		assert.equal(output.textContent, 'number:5');
	}
});
