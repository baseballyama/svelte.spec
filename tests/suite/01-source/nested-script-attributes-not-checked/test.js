import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.structure.nested-script"],
	description: "A script element that is not at the top level is an element: its attributes are not checked as script attributes",
	kind: 'compile',
	warnings: []
});
