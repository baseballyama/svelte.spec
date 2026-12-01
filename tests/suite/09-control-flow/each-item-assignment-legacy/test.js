import { defineTest } from '#harness';

export default defineTest({
	spec: ["each.context-bindings"],
	description: "In legacy mode, the each context may be reassigned",
	kind: 'compile',
	compileOptions: {"runes":false},
	warnings: []
});
