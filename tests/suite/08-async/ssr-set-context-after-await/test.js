import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.script.set-context', 'async.ssr.script'],
	description: 'Server rendering: calling setContext after a top-level await rejects the render with set_context_after_init',
	kind: 'ssr',
	compileOptions: { experimental: { async: true } },
	runtimeError: 'set_context_after_init'
});
