import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.element.end-tag-whitespace","markup.element.syntax"],
	description: "An end tag may contain white space before `>`",
	kind: "compile",
	warnings: []
});
