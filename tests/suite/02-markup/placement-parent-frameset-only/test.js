import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.placement.parent"],
	description: "Invalid nesting is rejected: frameset only allows frame",
	kind: 'compile-error',
	error: { code: 'node_invalid_placement' }
});
