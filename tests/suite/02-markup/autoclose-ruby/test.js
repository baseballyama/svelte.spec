import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.autoclose.start-tag"],
	description: "rt and rp close each other",
	kind: "compile-warning",
	warnings: ["element_implicitly_closed","element_implicitly_closed","element_implicitly_closed"]
});
