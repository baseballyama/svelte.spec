import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.runes"],
	description: "Other runes that are allowed in an instance-script initializer ($state.snapshot, $effect.tracking, $inspect) are allowed",
	kind: "compile",
	warnings: []
});
