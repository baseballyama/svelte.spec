import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.server.abort-signal', 'async.ssr.abort-signal-outside-render'],
	description:
		'On the server, getAbortSignal() called outside all renderings while an expression of a rendering waits at its second await returns a signal that is not the one of the rendering and is not aborted when the rendering ends (server only: about server rendering)',
	kind: 'runtime',
	modes: ['server'],
	isolate: true,
	compileOptions: { experimental: { async: true } },

	async testServer({ module, assert }) {
		const { body, same, aborted } = await module.run();
		assert.htmlEqual(body, '3');
		assert.equal(same, false);
		assert.equal(aborted, false);
	}
});
