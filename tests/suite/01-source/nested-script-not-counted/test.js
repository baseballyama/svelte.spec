import { defineTest } from '#harness';

export default defineTest({
spec: ["source.structure.nested-script"],
	description: "A script element inside an element is part of the template and does not conflict with the instance script",
	kind: 'compile',
	warnings: []
});
