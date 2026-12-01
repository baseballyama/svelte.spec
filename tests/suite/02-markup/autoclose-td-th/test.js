import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.autoclose.start-tag", "html.autoclose.warning-start"],
	description: "td and th are closed by td, th and tr",
	kind: 'compile-warning',
	warnings: ["element_implicitly_closed", "element_implicitly_closed", "element_implicitly_closed", "element_implicitly_closed", "element_implicitly_closed"]
});
