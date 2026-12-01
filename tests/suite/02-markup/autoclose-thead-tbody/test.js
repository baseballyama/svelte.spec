import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.autoclose.start-tag", "html.autoclose.warning-start"],
	description: "thead is closed by tbody and tfoot, and tbody by tbody and tfoot",
	kind: 'compile-warning',
	warnings: ["element_implicitly_closed", "element_implicitly_closed", "element_implicitly_closed", "element_implicitly_closed"]
});
