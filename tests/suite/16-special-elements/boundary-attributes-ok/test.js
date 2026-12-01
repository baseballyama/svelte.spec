import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-boundary.attributes-ok"],
	description: "onerror, failed and pending with expression values, and a boundary without attributes",
	kind: 'compile',
	warnings: []
});
