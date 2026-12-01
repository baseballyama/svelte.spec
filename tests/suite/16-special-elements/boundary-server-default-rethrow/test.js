import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.server.default-rethrow'],
	description: 'Without transformError, server rendering rethrows errors even in a boundary with a failed snippet',
	kind: 'ssr',
	runtimeError: 'spec_server_error'
});
