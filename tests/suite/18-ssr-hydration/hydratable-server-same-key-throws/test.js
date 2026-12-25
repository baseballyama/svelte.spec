import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydratable.server.same-key-throws', 'api.hydratable.server.same-key'],
	description: 'In development mode, a later call of hydratable with a key that has an entry throws when its fn throws or returns a value that is not serializable; the entry is kept, and the next call returns its value',
	kind: 'ssr',
	compileOptions: { dev: true, experimental: { async: true } },
	html: '<p>1|threw|threw|returned 1</p>'
});
