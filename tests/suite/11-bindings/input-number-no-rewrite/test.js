import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.value.number-same'],
	description: 'A number input is not rewritten when its text converts to the bound number (00 stays 00)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync }) {
		const [input] = target.querySelectorAll('input');
		const [zero, two] = target.querySelectorAll('button');
		input.value = '00';
		input.dispatchEvent(new window.Event('input'));
		flushSync();
		two.click();
		flushSync();
		assert.equal(input.value, '2');
		input.value = '00';
		input.dispatchEvent(new window.Event('input'));
		flushSync();
		zero.click();
		flushSync();
		assert.equal(input.value, '00');
	}
});
