import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydratable.server.clobbering'],
	description: 'In development mode, two hydratable values for the same key that differ only in the fulfillment value of a promise nested three levels deep fail the render with hydratable_clobbering (port of server-side-rendering/hydratable-clobbering-complicated)',
	kind: 'ssr',
	compileOptions: { dev: true, experimental: { async: true } },
	runtimeError: 'hydratable_clobbering'
});
