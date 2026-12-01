import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.dollar.unchecked', 'scope.shadowing'],
	description: 'Template bindings whose names start with a single $ denote those bindings at runtime',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<p>0:10</p><p>1:20</p><p>param</p>'
});
