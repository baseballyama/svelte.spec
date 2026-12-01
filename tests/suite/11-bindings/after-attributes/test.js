import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.runtime.after-attributes'],
	description: 'A binding observes the attributes of its element, including spread ones, as already applied: a spread type=number gives number coercion',
	kind: 'runtime',
	ssrHtml: '<input type="number" value="1" /><output>number</output>',

	test({ target, assert, flushSync }) {
		const [input] = target.querySelectorAll('input');
		const [output] = target.querySelectorAll('output');
		assert.equal(input.value, '1');
		input.value = '4';
		input.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.equal(output.textContent, 'number');
	}
});
