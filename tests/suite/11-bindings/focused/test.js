import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.focused', 'bind.readonly.initial', 'bind.runtime.function-readonly', 'bind.server.omitted'],
	description: 'bind:focused is written at setup and on focus and blur with whether the element is the active element; a read-only binding may use any getter',
	kind: 'runtime',
	ssrHtml: '<input /><button>b</button><output>initial </output>',

	test({ target, assert, flushSync }) {
		const [input] = target.querySelectorAll('input');
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.equal(output.textContent, 'false false');

		input.focus();
		flushSync();
		assert.equal(output.textContent, 'true false');

		button.focus();
		flushSync();
		assert.equal(output.textContent, 'false false,true');
		button.blur();
	}
});
