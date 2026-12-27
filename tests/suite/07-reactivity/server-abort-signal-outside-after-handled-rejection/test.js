import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.server.abort-signal', 'async.ssr.abort-signal-outside-render'],
	description:
		'On the server, getAbortSignal() called outside all renderings, after a boundary of a waiting rendering has handled a rejection, returns a signal that is not aborted when that rendering ends (server only: about server rendering)',
	kind: 'runtime',
	modes: ['server'],
	isolate: true,
	compileOptions: { experimental: { async: true } },

	async testServer({ module, assert }) {
		const { body, aborted } = await module.run();
		assert.htmlEqual(body, '<b>failed</b><i>1</i>');
		assert.equal(aborted, false);
	}
});
