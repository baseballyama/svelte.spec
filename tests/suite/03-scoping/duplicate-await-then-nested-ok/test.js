import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.duplicate","scope.await"],
	description: "Near miss: a {@const} nested in a block inside the then branch may shadow the then value",
	kind: 'compile',
	compileOptions: {runes: true},
	warnings: []
});
