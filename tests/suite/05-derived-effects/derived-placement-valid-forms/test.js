import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.placement.valid"],
	description: "Variable declarators (also nested in functions and destructuring), class fields, private fields and constructor-root this assignments are valid placements",
	kind: 'compile',
	warnings: []
});
