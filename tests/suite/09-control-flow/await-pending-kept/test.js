import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.pending-kept'],
	description: 'When the expression changes to another unsettled thenable while the pending fragment is rendered, the pending content is kept',
	kind: 'runtime',
	html: '<button>switch</button><output><i>pending</i></output>',

	async test({ target, assert, flushSync, logs }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		await new Promise((r) => setTimeout(r, 0));
		const i = output.querySelector('i');
		button.click();
		flushSync();
		await new Promise((r) => setTimeout(r, 0));
		button.click();
		flushSync();
		await new Promise((r) => setTimeout(r, 0));
		assert.equal(output.querySelector('i'), i);
		assert.deepEqual(logs, ['pending']);
	},

	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['pending']);
	}
});
