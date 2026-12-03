import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.error.boundary', 'async.pending.initial'],
	description: 'A rejection of the async collection expression of an each block is passed to the nearest error boundary, which replaces its pending snippet with the failed snippet (ported from the reference sample async-error-in-block-expression); the server renders the pending snippet',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	html: 'loading',

	async test({ assert, target, tick }) {
		await tick();
		assert.htmlEqual(target.innerHTML, 'oops');
	}
});
