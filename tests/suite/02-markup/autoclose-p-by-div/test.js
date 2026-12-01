import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.autoclose.start-tag"],
	description: "A div start tag closes an open p",
	kind: "runtime",
	html: "<p>a</p><div>b</div>",
	warnings: ["element_implicitly_closed"]
});
