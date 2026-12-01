import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.ignore.legacy-list"],
	description: "In legacy mode a dashed code also ignores its underscore replacement",
	kind: "compile",
	warnings: []
});
