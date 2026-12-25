import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydratable.server.same-key'],
	description: 'In production mode, a later call of hydratable with a key that has an entry returns the value of the entry, also when its fn would throw or return a value that is not serializable',
	kind: 'ssr',
	compileOptions: { dev: false, experimental: { async: true } },
	html: '<p>1|returned 1|returned 1|returned 1</p>'
});
