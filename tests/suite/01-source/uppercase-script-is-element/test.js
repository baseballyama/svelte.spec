import { defineTest } from '#harness';

export default defineTest({
spec: ["source.structure.case-sensitive"],
	description: "A top-level <SCRIPT> element is an element of the template, so it does not conflict with the instance script",
	kind: 'compile',
	warnings: []
});
