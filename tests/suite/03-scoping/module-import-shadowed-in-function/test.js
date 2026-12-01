import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.module-import-conflict"],
	description: "Near miss: a nested declaration may shadow a module-script import",
	kind: 'compile',
	compileOptions: {runes: true},
	warnings: []
});
