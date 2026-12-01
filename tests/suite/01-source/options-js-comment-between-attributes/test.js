import { defineTest } from '#harness';

export default defineTest({
spec: ["options.element.unknown-attribute"],
	description: "JavaScript comments may appear between attributes of <svelte:options>",
	kind: 'compile',
	warnings: []
});
