import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.ssr.sync-invalid'],
	description: 'Async work in the pending snippet itself is not inside the content of the boundary: a synchronous read of the result of render() throws await_invalid',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	runtimeError: 'await_invalid',

	testServer({ module }) {
		module.sync_body();
	}
});
