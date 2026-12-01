import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.ignore.unknown-code"],
	description: "In legacy mode an unknown code does not warn",
	kind: "compile",
	warnings: []
});
