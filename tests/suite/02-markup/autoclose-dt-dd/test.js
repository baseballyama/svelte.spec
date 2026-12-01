import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.autoclose.start-tag"],
	description: "dt and dd close each other",
	kind: "runtime",
	html: "<dl><dt>a</dt><dd>b</dd><dt>c</dt></dl>",
	warnings: ["element_implicitly_closed","element_implicitly_closed","element_implicitly_closed"]
});
