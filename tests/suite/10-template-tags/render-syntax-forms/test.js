import { defineTest } from '#harness';

export default defineTest({
	spec: ["render.syntax", "render.renders"],
	description: "Render tags accept identifiers, member callees, optional calls, conditional callees and calls of calls",
	kind: "runtime",
	html: "<p><i>a</i><i>o</i><b>b</b><i>p</i><i>c</i></p>"
});
