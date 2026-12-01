import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydratable.server.context'],
	description: 'hydratable called during a synchronous render (the result is read, not awaited) throws server_context_required',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	runtimeError: 'server_context_required',
	testServer({ module }) {
		module.sync_render();
	}
});
