import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-window.event-attributes-allowed"],
	description: "Event attributes in all forms are accepted on svelte:window",
	kind: 'compile',
	compileOptions: {"runes":true},
	warnings: []
});
