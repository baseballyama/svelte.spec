import { defineTest } from '#harness';

export default defineTest({
	spec: ["await.opening-whitespace"],
	description: "White space before :then or :catch without a pattern is allowed in runes mode",
	kind: 'compile',
	compileOptions: {"runes":true},
	warnings: []
});
