import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydratable.server.value', 'api.hydratable.server.same-key'],
	description: 'A call of hydratable whose fn throws adds no entry: the next call with the key calls its fn, and later calls return the value of that call',
	kind: 'ssr',
	compileOptions: { experimental: { async: true } },
	html: '<p>true 2 true</p>'
});
