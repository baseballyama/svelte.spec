import { defineTest } from '#harness';

export default defineTest({
	spec: ["conformance.profile.legacy"],
	description: "A component without runes is not in legacy mode when <svelte:options runes={true}> is given: export let is then rejected",
	kind: "compile-error",
	compileOptions: {},
	error: {"code":"legacy_export_invalid"}
});
