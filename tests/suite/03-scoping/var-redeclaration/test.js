import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.duplicate"],
	description: "Near miss: two var declarations of one name are allowed",
	kind: 'compile',
	compileOptions: {runes: true},
	warnings: []
});
