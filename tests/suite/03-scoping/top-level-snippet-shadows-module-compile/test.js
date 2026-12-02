import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.top-level-snippet-shadows-module', 'scope.top-level-namespace'],
	description: 'Near miss: a top-level snippet may have the name of a module-script declaration; this is not declaration_duplicate',
	kind: 'compile',
	compileOptions: { runes: true },
	warnings: []
});
