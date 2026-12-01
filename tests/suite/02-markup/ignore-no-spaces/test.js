import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.ignore.syntax"],
	description: "No white space is needed after `<!--`",
	kind: "compile",
	warnings: []
});
