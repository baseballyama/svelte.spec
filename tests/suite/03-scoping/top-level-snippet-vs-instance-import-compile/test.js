import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.top-level-namespace', 'scope.top-level-snippet-shadows-module'],
	description: 'Near miss: a top-level snippet may have the name of an instance import (declared in the module scope); this is not declaration_duplicate',
	kind: 'compile',
	compileOptions: { runes: true },
	warnings: []
});
