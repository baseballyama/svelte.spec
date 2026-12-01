import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.autoclose.end-tag","html.autoclose.warning-end"],
	description: "An end tag for an ancestor closes the open elements in between",
	kind: "runtime",
	html: "<div><p><b>text</b></p></div><span>after</span>",
	warnings: ["element_implicitly_closed","element_implicitly_closed"]
});
