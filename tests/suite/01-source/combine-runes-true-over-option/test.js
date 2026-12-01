import { defineTest } from '#harness';

export default defineTest({
spec: ["options.combine.runes-false-wins", "options.combine.element-wins"],
	description: "<svelte:options runes /> wins over runes: false: export let is an error",
	kind: 'compile-error',
	compileOptions: {"runes":false},
	error: { code: "legacy_export_invalid" }
});
