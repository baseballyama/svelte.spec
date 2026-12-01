import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.property.bidirectional', 'bind.indeterminate', 'bind.server.omitted'],
	description: 'bind:indeterminate sets the indeterminate property and reads it back on change; it is not rendered on the server',
	kind: 'runtime',
	ssrHtml: '<input type="checkbox" /><button>indeterminate</button><output>false true</output>',

	test({ target, assert, flushSync }) {
		const [input] = target.querySelectorAll('input');
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.equal(input.indeterminate, true);

		input.click();
		flushSync();
		assert.equal(input.indeterminate, false);
		assert.equal(output.textContent, 'true false');

		button.click();
		flushSync();
		assert.equal(input.indeterminate, true);
	}
});
