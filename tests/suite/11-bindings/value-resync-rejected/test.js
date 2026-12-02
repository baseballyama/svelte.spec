import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.value.resync', 'bind.runtime.function'],
	description: 'When the setter of a function binding rejects a typed value, so that the bound value does not change, the input shows the bound value again once the next tick has passed',
	kind: 'runtime',
	ssrHtml: '<input value="abc" /><output>abc</output>',

	async test({ target, assert, flushSync, tick }) {
		const [input] = target.querySelectorAll('input');
		const [output] = target.querySelectorAll('output');
		input.value = 'ab';
		input.dispatchEvent(new window.Event('input'));
		flushSync();
		await tick();
		assert.equal(output.textContent, 'ab');
		assert.equal(input.value, 'ab');

		input.value = 'abcd';
		input.dispatchEvent(new window.Event('input'));
		flushSync();
		await tick();
		assert.equal(output.textContent, 'ab');
		assert.equal(input.value, 'ab');
	}
});
