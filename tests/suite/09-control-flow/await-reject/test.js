import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.rejected', 'await.server.pending'],
	description: 'When the promise is rejected the catch branch is shown with the rejection reason',
	kind: 'runtime',
	html: '<button>reject</button><output><i>pending</i></output>',

	async test({ target, assert }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		button.click();
		await Promise.resolve();
		await Promise.resolve();
		assert.htmlEqual(output.innerHTML, '<s>oops</s>');
	}
});
