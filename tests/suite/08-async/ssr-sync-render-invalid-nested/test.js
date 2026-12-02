import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.ssr.sync-invalid'],
	description: 'Reading the result of render() synchronously throws await_invalid when an await is in a child component inside a boundary without a pending snippet',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	runtimeError: 'await_invalid',

	testServer({ module }) {
		module.sync_body();
	}
});
