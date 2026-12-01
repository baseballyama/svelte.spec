import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-element.syntax","svelte-boundary.syntax-self-closing"],
	description: "Every special element accepts the general element syntax",
	kind: 'compile',
	warnings: []
});
