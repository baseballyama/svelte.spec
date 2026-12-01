import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.name.valid-forms"],
	description: "Custom element names, prefixed names, and `!` names are valid",
	kind: "compile",
	warnings: []
});
