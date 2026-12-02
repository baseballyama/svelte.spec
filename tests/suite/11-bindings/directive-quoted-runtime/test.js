import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.syntax.quoted'],
	description: 'A quoted directive value consisting of one expression tag binds that expression in both directions',
	kind: 'runtime',
	ssrHtml: '<input value="a" /><output>a</output>',

	test({ target, assert, flushSync }) {
		const [input] = target.querySelectorAll('input');
		const [output] = target.querySelectorAll('output');
		assert.equal(input.value, 'a');
		input.value = 'b';
		input.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.equal(output.textContent, 'b');
	}
});
