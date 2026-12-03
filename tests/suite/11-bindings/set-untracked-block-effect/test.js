import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.runtime.set-untracked'],
	description: 'A binding may assign its bound value when the element changes while a block effect runs (the condition of an if block dispatches the input event), where a write by the block expression itself would be rejected (client and hydrate: events and effects are client behaviors)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	ssrHtml: '<input value="a" /><p>shown</p><button>hide</button><output>a</output>',

	test({ target, assert, flushSync }) {
		const [input] = target.querySelectorAll('input');
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.equal(input.value, 'a');

		button.click();
		flushSync();
		assert.equal(target.querySelectorAll('p').length, 0);
		assert.equal(input.value, 'changed');
		assert.equal(output.textContent, 'changed');
	}
});
