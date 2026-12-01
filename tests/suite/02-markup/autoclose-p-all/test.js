import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.autoclose.start-tag", "html.autoclose.warning-start"],
	description: "p is closed by each of the start tags listed for it",
	kind: 'compile-warning',
	warnings: ["element_implicitly_closed", "element_implicitly_closed", "element_implicitly_closed", "element_implicitly_closed", "element_implicitly_closed", "element_implicitly_closed", "element_implicitly_closed", "element_implicitly_closed", "element_implicitly_closed", "element_implicitly_closed", "element_implicitly_closed", "element_implicitly_closed", "element_implicitly_closed", "element_implicitly_closed", "element_implicitly_closed", "element_implicitly_closed", "element_implicitly_closed", "element_implicitly_closed", "element_implicitly_closed", "element_implicitly_closed", "element_implicitly_closed", "element_implicitly_closed", "element_implicitly_closed", "element_implicitly_closed", "element_implicitly_closed", "element_implicitly_closed", "element_implicitly_closed"]
});
