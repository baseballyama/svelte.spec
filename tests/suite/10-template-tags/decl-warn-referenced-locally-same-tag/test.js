import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.warn.referenced-locally"],
	description: "A read of a primitive state in a later declarator of the same declaration tag emits state_referenced_locally; reads inside $derived and inside a function do not (ported from validator/declaration-tag-state-referenced-locally)",
	kind: 'compile-warning',
	warnings: ["state_referenced_locally"]
});
