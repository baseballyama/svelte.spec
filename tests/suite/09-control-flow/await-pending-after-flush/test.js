import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.pending', 'await.fulfilled'],
	description: 'When the expression becomes a promise that has not settled, the pending branch is shown no later than the end of the next flush, and the then branch when it fulfils (svelte test await-pending-wait)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>slow</button><output><i>pending</i></output>',

	async test({ target, assert, flushSync }) {
		const [slow] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		await Promise.resolve();
		await Promise.resolve();
		await Promise.resolve();
		assert.htmlEqual(output.innerHTML, '<b>a</b>');

		slow.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<i>pending</i>');

		await new Promise((r) => setTimeout(r, 40));
		assert.htmlEqual(output.innerHTML, '<b>later</b>');
	}
});
