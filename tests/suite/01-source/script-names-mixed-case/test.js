import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.structure.case-sensitive"],
	description: "A top-level <sCRIPT> element is a regular element of the template, so it does not conflict with the instance script",
	kind: "compile",
	warnings: []
});
