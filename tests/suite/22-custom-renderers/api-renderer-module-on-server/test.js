import { defineTest } from '#harness';

export default defineTest({
	spec: ['renderer.server.module-stub'],
	description: 'Where svelte resolves to its server implementation, createRenderer of svelte/renderer throws custom_renderer_unavailable_on_server (server only)',
	kind: 'runtime',
	modes: ['server'],
	runtimeError: 'custom_renderer_unavailable_on_server',
	testServer({ module }) {
		module.createRenderer({});
	}
});
