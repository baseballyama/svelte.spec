import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.autoclose.start-tag", "html.autoclose.warning-start"],
	description: "tfoot is closed by tbody",
	kind: 'compile-warning',
	warnings: ["element_implicitly_closed"]
});
