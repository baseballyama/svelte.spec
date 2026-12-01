import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.module-import-conflict"],
	description: "Near miss: only variable declarations conflict with a module-script import",
	kind: 'compile',
	compileOptions: {runes: true},
	warnings: []
});
