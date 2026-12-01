import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.autoclose.start-tag", "html.autoclose.warning-start"],
	description: "tr is closed by tr and tbody",
	kind: 'compile-warning',
	warnings: ["element_implicitly_closed", "element_implicitly_closed"]
});
