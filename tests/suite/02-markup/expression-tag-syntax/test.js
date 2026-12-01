import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.expression-tag.syntax"],
	description: "Expression tags accept white space, comments and sequence expressions",
	kind: "runtime",
	html: "<p>2|a|b|c|d</p>"
});
