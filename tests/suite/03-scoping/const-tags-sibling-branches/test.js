import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.duplicate","scope.fragment"],
	description: "Near miss: the branches of a block are different scopes",
	kind: 'compile',
	warnings: []
});
