import { defineTest } from '#harness';

export default defineTest({
	spec: ["await.syntax"],
	description: "All forms of the await block are accepted",
	kind: 'compile',
	compileOptions: {"runes":true},
	warnings: []
});
