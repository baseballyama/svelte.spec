import { defineTest } from '#harness';

export default defineTest({
	spec: ["await.opening-whitespace"],
	description: "In legacy mode, white space before #await, :then and :catch is allowed",
	kind: 'compile',
	compileOptions: {"runes":false},
	warnings: []
});
