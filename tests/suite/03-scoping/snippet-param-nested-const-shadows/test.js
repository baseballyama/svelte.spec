import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.duplicate","scope.shadowing"],
	description: "Near miss: a {@const} in a nested fragment of a snippet may reuse a parameter name",
	kind: 'compile',
	warnings: []
});
