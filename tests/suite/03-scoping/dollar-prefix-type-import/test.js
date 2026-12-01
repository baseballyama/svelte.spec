import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.dollar.type-import-exempt"],
	description: "Type-only imports may start with $",
	kind: 'compile',
	compileOptions: {runes: true},
	warnings: []
});
