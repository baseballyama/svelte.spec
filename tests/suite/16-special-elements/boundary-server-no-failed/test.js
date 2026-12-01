import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.server.no-failed'],
	description: 'Server rendering rethrows errors in a boundary without a failed snippet',
	kind: 'ssr',
	runtimeError: 'spec_server_error'
});
