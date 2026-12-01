import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.ssr.error-failed', 'async.ssr.error-rejects'],
	description: 'During asynchronous server rendering, a rejected await inside a boundary with a failed snippet renders the failed snippet with the value returned by transformError; without transformError the promise of render() rejects',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },

	async testServer({ assert, module }) {
		assert.htmlEqual(await module.with_transform(), '<p>failed T:boom</p>');
		assert.equal(await module.without_transform(), 'rejected boom');
	}
});
