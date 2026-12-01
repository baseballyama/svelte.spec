import { defineTest } from '#harness';

export default defineTest({
	spec: ["style.duplicate"],
	description: "Property names of style: directives are compared case-sensitively for attribute_duplicate: style:color and style:COLOR are accepted",
	kind: 'compile',
	warnings: []
});
