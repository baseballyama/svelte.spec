import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.files', 'bind.server.omitted', 'bind.hydrate.files'],
	description: 'bind:files writes the FileList of the input on change; nothing is rendered for it on the server; on hydration the binding takes the FileList of the input',
	kind: 'runtime',
	ssrHtml: '<input type="file" /><output>undefined</output>',

	test({ target, assert, flushSync, mode }) {
		const [input] = target.querySelectorAll('input');
		const [output] = target.querySelectorAll('output');
		assert.equal(output.textContent, mode === 'hydrate' ? '0' : 'undefined');
		input.dispatchEvent(new window.Event('change'));
		flushSync();
		assert.equal(output.textContent, '0');
	}
});
