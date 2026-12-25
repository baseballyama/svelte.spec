import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydratable.server.unresolved'],
	description: 'A hydratable promise that the instance script awaited has settled when the content of the render has been produced, so unresolved_hydratable is not emitted, also when nothing in the template depends on it (production mode)',
	kind: 'ssr',
	compileOptions: { experimental: { async: true } },
	html: '<p>x</p>',
	runtimeWarnings: []
});
