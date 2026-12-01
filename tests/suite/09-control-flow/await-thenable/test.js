import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.thenable', 'await.server.pending'],
	description: 'Any object with a callable then property is treated as a promise: its then method is called with fulfilment and rejection callbacks',
	kind: 'runtime',
	html: '<button>resolve</button><output><i>pending</i></output>',

	async test({ target, assert }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		await Promise.resolve();
		assert.htmlEqual(target.querySelector('output').innerHTML, '<b>custom</b>');
	}
});
