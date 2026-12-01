import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.autoclose.end-tag"],
	description: "A component end tag closes regular elements opened inside it",
	kind: "runtime",
	html: "<div><p>text</p></div>",
	warnings: ["element_implicitly_closed"]
});
