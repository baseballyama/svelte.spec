import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.top-level-namespace","scope.shadowing"],
	description: "Near miss: a snippet that is not at the top level may shadow an instance declaration",
	kind: 'compile',
	warnings: []
});
