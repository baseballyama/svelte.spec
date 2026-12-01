import { defineTest } from '#harness';

export default defineTest({
spec: ["source.structure.nested-style"],
	description: "A style element inside an element is part of the template and does not conflict with the style sheet",
	kind: 'compile',
	warnings: []
});
