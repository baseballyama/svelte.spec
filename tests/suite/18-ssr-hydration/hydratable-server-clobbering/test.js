import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydratable.server.clobbering'],
	description: 'In development mode, a second hydratable call with the same key and a value that serializes differently fails the render with hydratable_clobbering',
	kind: 'ssr',
	compileOptions: { dev: true, experimental: { async: true } },
	runtimeError: 'hydratable_clobbering'
});
