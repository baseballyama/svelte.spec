import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.ignore.parse-warnings","html.autoclose.warning-end"],
	description: "svelte-ignore does not suppress element_implicitly_closed",
	kind: "compile",
	warnings: ["element_implicitly_closed"]
});
