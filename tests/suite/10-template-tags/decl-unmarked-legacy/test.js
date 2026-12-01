import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.legacy"],
	description: "A declaration tag in an unmarked component without runes is accepted",
	kind: "compile",
	warnings: []
});
