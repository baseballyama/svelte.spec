import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.sync-settle', 'await.rejected', 'await.server.pending'],
	description: 'A thenable that calls its rejection callback synchronously from within then renders the catch clause when the block is first rendered, also during hydration over the server-rendered pending fragment (reference defect: hydration puts the catch content inside the pending element and warns hydration_mismatch)',
	kind: 'runtime',
	html: '<output><s>sync error</s></output>',
	ssrHtml: '<output><i>pending</i></output>',

	async test({ target, assert, flushSync }) {
		const [output] = target.querySelectorAll('output');
		await Promise.resolve();
		await Promise.resolve();
		await Promise.resolve();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<s>sync error</s>');
	}
});
