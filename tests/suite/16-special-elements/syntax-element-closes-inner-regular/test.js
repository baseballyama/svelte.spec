import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-element.syntax"],
	description: "The end tag of a special element closes an inner regular element implicitly",
	kind: 'compile',
	warnings: ["element_implicitly_closed"]
});
