import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.autoclose.start-tag"],
	description: "A pre start tag closes an open p (and pre is not mistaken for p)",
	kind: "runtime",
	html: "<section><p>a</p><pre>b</pre></section>",
	warnings: ["element_implicitly_closed"]
});
