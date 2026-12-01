import { defineTest } from '#harness';

export default defineTest({
	spec: ["const.runes-in-initializer"],
	description: "Runes that are allowed in an instance-script initializer other than $state and $derived ($state.snapshot, $effect.tracking, $effect.pending, $inspect) are allowed in a const tag",
	kind: "compile",
	compileOptions: {"runes":true},
	warnings: []
});
