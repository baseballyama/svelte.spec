import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.pending', 'await.fulfilled'],
	description: 'When the expression changes to an unsettled promise, the pending branch replaces the then branch by the next flush',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ target, assert, flushSync }) {
		const [next, resolve] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		await new Promise((r) => setTimeout(r, 0));
		assert.htmlEqual(output.innerHTML, '<b>1</b>');
		next.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<i>pending</i>');
		resolve.click();
		await new Promise((r) => setTimeout(r, 0));
		assert.htmlEqual(output.innerHTML, '<b>2</b>');
	}
});
