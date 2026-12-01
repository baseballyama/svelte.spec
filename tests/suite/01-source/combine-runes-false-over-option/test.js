import { defineTest } from '#harness';

export default defineTest({
spec: ["options.combine.runes-false-wins", "options.combine.element-wins"],
	description: "<svelte:options runes={false} /> wins over runes: true: export let is a prop",
	kind: 'compile',
	compileOptions: {"runes":true},
	warnings: []
});
