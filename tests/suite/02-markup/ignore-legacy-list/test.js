import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.ignore.legacy-list"],
	description: "In legacy mode every word is a code",
	kind: "compile",
	warnings: []
});
