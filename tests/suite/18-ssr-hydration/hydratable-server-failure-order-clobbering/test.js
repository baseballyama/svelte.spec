import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydratable.server.clobbering', 'api.hydratable.server.rejected'],
	description: 'When a later call with the same key gives another value and the promise of another entry is rejected, the render fails with hydratable_clobbering, although the rejected entry is the first of the table: the comparisons are checked before the entries',
	kind: 'ssr',
	compileOptions: { dev: true, experimental: { async: true } },
	runtimeError: 'hydratable_clobbering'
});
