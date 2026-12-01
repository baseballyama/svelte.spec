import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.property.bidirectional', 'bind.open', 'bind.server.open'],
	description: 'bind:open sets the open property of details and reads it back on toggle; the server renders the open attribute',
	kind: 'runtime',
	ssrHtml: '<details open><summary>s</summary></details><button>close</button><output>true</output>',

	async test({ target, assert, flushSync }) {
		const [details] = target.querySelectorAll('details');
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.equal(details.open, true);

		button.click();
		flushSync();
		assert.equal(details.open, false);

		details.open = true;
		details.dispatchEvent(new window.Event('toggle'));
		flushSync();
		assert.equal(output.textContent, 'true');
	}
});
