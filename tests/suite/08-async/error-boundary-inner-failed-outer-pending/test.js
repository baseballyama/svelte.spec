import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.error.boundary', 'async.pending.initial'],
	description: 'A rejection is handled by the nearest boundary that handles errors: an inner boundary without a pending snippet shows its failed snippet, and the content of the outer boundary, which shows its pending snippet, appears around it',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },
	html: '<p>loading</p>',

	async test({ assert, target, tick }) {
		await tick();
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>inner failed: inner</p><p>sibling</p>');
	}
});
