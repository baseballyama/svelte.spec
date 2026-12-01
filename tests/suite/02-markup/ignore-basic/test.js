import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.ignore.suppress","markup.ignore.syntax"],
	description: "A svelte-ignore comment suppresses a warning on the next element and its descendants",
	kind: "compile",
	warnings: []
});
