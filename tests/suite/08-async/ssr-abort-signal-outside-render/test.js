import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.ssr.abort-signal-outside-render'],
	description: 'On the server, getAbortSignal() called outside any render returns an AbortSignal that is not aborted (server only: on the client the same call throws get_abort_signal_outside_reaction)',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },

	async testServer({ assert, module }) {
		const signal = module.signal();
		assert.ok(signal instanceof AbortSignal);
		assert.equal(signal.aborted, false);
		await new Promise((f) => setTimeout(f, 0));
		assert.equal(signal.aborted, false);
	}
});
