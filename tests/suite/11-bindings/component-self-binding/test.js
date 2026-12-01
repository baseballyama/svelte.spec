import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.component.dynamic', 'bind.component.set'],
	description: 'A prop binding on svelte:self passes the bound prop through recursive instances in both directions',
	kind: 'runtime',
	ssrHtml: '<input value="a" /><output>a</output>',

	test({ target, assert, flushSync }) {
		const [input] = target.querySelectorAll('input');
		const [output] = target.querySelectorAll('output');
		assert.equal(input.value, 'a');
		input.value = 'b';
		input.dispatchEvent(new window.Event('input', { bubbles: true }));
		flushSync();
		assert.equal(output.textContent, 'b');
	}
});
