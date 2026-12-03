import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.ssr.sync-pending', 'async.ssr.await-render'],
	description: 'Async work inside a boundary with a pending snippet is not evaluated by the server, so a synchronous render succeeds; awaiting render() resolves async work',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },

	async testServer({ module, assert }) {
		assert.htmlEqual(module.sync_body('pending'), '<p>loading</p>');
		assert.htmlEqual(await module.async_body(), '<p>hello</p>');
	}
});
