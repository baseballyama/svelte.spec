import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydratable.server.clobbering-equal'],
	description: 'In development mode, two hydratable values for the same key whose promises fulfill with equal values do not fail the render, even if the promises settle at different times',
	kind: 'ssr',
	compileOptions: { dev: true, experimental: { async: true } },
	html: '<p>1 true</p>'
});
