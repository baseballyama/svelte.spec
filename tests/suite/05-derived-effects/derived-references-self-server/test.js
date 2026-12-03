import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.self-reference', 'derived.server'],
	description: 'On the server, in development mode, reading a derived that reads itself throws an exception (its type is implementation-defined on the server)',
	kind: 'ssr',
	compileOptions: { dev: true },
	html: '<p>threw</p>'
});
