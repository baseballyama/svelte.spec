import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.placement.valid","derived.class-field.override"],
	description: "Assigning a private field whose name matches a public derived field, in the constructor, is accepted (ported from validator/reassign-derived-private-public-field)",
	kind: "compile",
	warnings: []
});
