import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.duplicate"],
	description: "Names differing in case, an attribute and a class: directive, and repeated spreads are not duplicates",
	kind: "compile",
	warnings: []
});
