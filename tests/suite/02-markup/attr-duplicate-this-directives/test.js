import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.duplicate"],
	description: "class:this and style:this directives are exempt from the duplicate check, as an attribute named this is",
	kind: "compile",
	warnings: []
});
