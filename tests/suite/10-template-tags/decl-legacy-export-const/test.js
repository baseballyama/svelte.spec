import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.legacy"],
	description: "An export specifier of a const binding does not mark the component as legacy",
	kind: "compile",
	warnings: []
});
