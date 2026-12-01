import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.pending', 'await.fulfilled', 'await.server.pending', 'await.hydrate.pending'],
	description: 'While the promise is pending the pending branch is shown (also on the server and after hydration); when it is fulfilled the then branch is shown with the value, without an explicit flush',
	kind: 'runtime',
	html: '<button>resolve</button><output><i>pending</i></output>',

	async test({ target, assert }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		button.click();
		await Promise.resolve();
		await Promise.resolve();
		assert.htmlEqual(output.innerHTML, '<b>done</b>');
	}
});
