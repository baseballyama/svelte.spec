import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.property.bidirectional', 'bind.open', 'bind.server.open'],
	description: 'bind:open writes the bound value without converting it and does not assign the property back at setup: an undefined bound value closes the details element and stays undefined',
	kind: 'runtime',
	ssrHtml: '<details><summary>s</summary>content</details><button>one</button><output>undefined</output>',

	test({ target, assert, flushSync }) {
		const [details] = target.querySelectorAll('details');
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.equal(details.open, false);
		assert.equal(output.textContent, 'undefined');
		button.click();
		flushSync();
		assert.equal(details.open, true);
		assert.equal(output.textContent, '1');
	}
});
