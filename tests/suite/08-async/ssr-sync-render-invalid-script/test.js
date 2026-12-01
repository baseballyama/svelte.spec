import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.ssr.sync-invalid'],
	description: 'Reading the result of render() synchronously throws await_invalid when template content depends on a binding set by a script step (a top-level await)',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	runtimeError: 'await_invalid',

	testServer({ module }) {
		module.sync_body();
	}
});
