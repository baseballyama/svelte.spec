import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.script.set-context'],
	description: 'Calling setContext after a top-level await throws set_context_after_init (client only; the server is covered by ssr-set-context-after-await)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },
	runtimeError: 'set_context_after_init',

	async test({ tick }) {
		await tick();
	}
});
