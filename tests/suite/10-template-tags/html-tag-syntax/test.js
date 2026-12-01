import { defineTest } from '#harness';

export default defineTest({
	spec: ["html-tag.syntax"],
	description: "HTML tags with arbitrary expressions are accepted",
	kind: "compile",
	warnings: []
});
