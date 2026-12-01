import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.syntax.modifiers'],
	description: 'Modifiers of a bind directive are accepted and have no effect; the binding name ends at the first |',
	kind: 'runtime',
	warnings: [],
	ssrHtml: '<input value="a" /><output>a</output>',

	test({ target, assert, flushSync }) {
		const [input] = target.querySelectorAll('input');
		const [output] = target.querySelectorAll('output');
		input.value = '  b  ';
		input.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.equal(output.textContent, '  b  ');
	}
});
